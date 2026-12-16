"""Export migration evidence from an already built domain library."""

import argparse
import json
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args], text=True).strip()


def transfer_modules(record, namespace):
    names = [row["module"] for row in record["modules"].values()] + record["updated_modules"]
    if record["repository"] != namespace or not names or len(names) != len(set(names)):
        raise ValueError("Invalid or overlapping transfer inventory")
    for name in names:
        if not name.startswith(namespace + ".") or not re.fullmatch(r"[\w']+(?:\.[\w']+)+", name):
            raise ValueError(f"Invalid local module {name}")
    return sorted(names)


def capture_drift(names, declarations, build, output):
    # Rendering can change after a namespace or import change. Preserve the
    # evidence so reviewers can compare types before changing any assessment.
    from qatlib_metadata.theorem_shards import load_index

    selected = set(names)
    expected = {fqn: row for fqn, row in load_index("metadata").items() if row["module"] in selected}
    missing = sorted(expected.keys() - declarations.keys())
    extra = sorted(declarations.keys() - expected.keys())
    mismatched = sorted(fqn for fqn in expected.keys() & declarations.keys()
                        if expected[fqn]["module"] != declarations[fqn]["module"])
    inventory = {"missing": missing, "extra": extra, "wrong_module": mismatched}
    (output / "inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
    differences = {}
    files = set()
    for fqn, row in declarations.items():
        if fqn in expected and row["statement_sha256"] != expected[fqn]["statement_sha256"]:
            differences[fqn] = {"module": row["module"], "expected": expected[fqn]["statement_sha256"],
                                "compiled": row["statement_sha256"]}
            files.add(row["file"])
    (output / "drift.json").write_text(json.dumps(differences, indent=2, sort_keys=True) + "\n")
    for file in sorted(files):
        for suffix in (".olean", ".olean.private", ".olean.server"):
            rel = Path(file).with_suffix(suffix)
            destination = output / "drift" / rel
            destination.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(build / rel, destination)
    print(f"Rendered statement differences: {len(differences)} across {len(files)} modules")
    if missing or extra or mismatched:
        raise ValueError(f"Transfer inventory differs: missing={missing[:8]} extra={extra[:8]} wrong_module={mismatched[:8]}")


def build_receipt(root, namespace, output):
    """Describe the local cache independently of this run's compiled registry."""
    build = root / ".lake/build"
    hashes = {}
    unsupported = []
    for path in sorted(build.rglob("*")):
        relative = path.relative_to(build).as_posix()
        if path.is_symlink() or not (path.is_file() or path.is_dir()):
            unsupported.append(relative)
        elif path.is_file():
            with path.open("rb") as handle:
                hashes[relative] = hashlib.file_digest(handle, "sha256").hexdigest()
    inputs = [namespace, namespace + ".lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    receipt = {
        "version": 1,
        "repository": os.environ.get("GITHUB_REPOSITORY"),
        "revision": git(root, "rev-parse", "HEAD"),
        "run": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "cache_key": os.environ.get("LIBRARY_CACHE_KEY"),
        "inputs": {path: git(root, "rev-parse", "HEAD:" + path) for path in inputs},
        "upstream": read("workflow/baseline.json")["qatlib"],
        "files": hashes,
        "unsupported_paths": unsupported,
    }
    (output / "build-cache.json").write_text(json.dumps(receipt, sort_keys=True) + "\n")
    print(f"Cached build inventory: {len(hashes)} files, {len(unsupported)} unsupported paths")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pin", action="store_true")
    mode.add_argument("--reference", type=Path)
    args = parser.parse_args()
    pin = read("workflow/baseline.json")["reference_metadata"]["commit"]
    if not re.fullmatch("[0-9a-f]{40}", pin):
        raise ValueError("Expected a fixed Metadata commit")
    if args.pin:
        print(f"metadata={pin}")
        return
    reference = args.reference.resolve()
    if git(reference, "rev-parse", "HEAD") != pin or git(reference, "status", "--porcelain", "--", "python"):
        raise ValueError("Check out the locked Metadata tools")
    sys.path.insert(0, str(reference / "python"))
    from qatlib_metadata.declarations import build_declaration_registry, load_verified_registry

    root = Path.cwd()
    namespace = tomllib.loads(Path("lakefile.toml").read_text())["name"]
    record = read("workflow/qatlib-transfer/manifest.json")
    names = transfer_modules(record, namespace)
    modules = [Path(*m.split(".")).with_suffix(".lean") for m in names]
    build = root / ".lake/build/lib/lean"
    out = root / ".lake/transfer-evidence"
    out.mkdir(exist_ok=True)
    build_receipt(root, namespace, out)
    registry = out / "declarations.jsonl"
    build_declaration_registry(
        root, build, modules, namespace=namespace, commit=git(root, "rev-parse", "HEAD"),
        out=registry, batch_size=96, timeout=420,
        extra_lean_paths=sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean")),
    )
    verified = load_verified_registry(registry, root)
    if set(verified["modules"]) != set(names):
        raise ValueError("Incomplete transfer inventory")
    print(f"Compiled {len(verified['declarations'])} declarations across {len(names)} modules")
    capture_drift(names, verified["declarations"], build, out)


if __name__ == "__main__":
    main()
