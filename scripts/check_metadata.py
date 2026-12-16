"""Validate the published v4 records and reader files without invoking Lean."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tomllib


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", required=True, type=Path, help="Pinned qatlib-metadata checkout")
    reference = parser.parse_args().reference.resolve()
    baseline = read("workflow/baseline.json")
    pin = baseline["reference_metadata"]["commit"]
    if subprocess.check_output(["git", "-C", reference, "rev-parse", "HEAD"], text=True).strip() != pin:
        raise SystemExit("Metadata checkout differs from workflow/baseline.json")
    if subprocess.check_output(["git", "-C", reference, "status", "--porcelain", "--",
                                "python", "metadata/schemas/v4"]):
        raise SystemExit("Modified Metadata tools or schemas")
    sys.path.insert(0, str(reference / "python"))
    from qatlib_metadata.schema import validate_tree
    from qatlib_metadata.web_reader import generate

    # Adapt the upstream namespaces exactly as the repository's exporter does.
    from export_metadata import adapt_schema
    schemas = Path("metadata/schemas/v4")
    for source in sorted((reference / schemas).glob("*.schema.json")):
        target = schemas / source.name
        if read(target) != adapt_schema(read(source)):
            raise SystemExit(f"{target}: schema differs from the pinned version")
    if not (reference / schemas / "paper.schema.json").is_file():
        raise SystemExit("Missing upstream v4 schemas")

    root = Path.cwd()
    errors = validate_tree(root)
    if errors:
        raise SystemExit("\n".join(f"{item.path}: {item.code}: {item.message}" for item in errors))
    local = tomllib.loads(Path("lakefile.toml").read_text())["name"]
    toolchain = Path("lean-toolchain").read_text().strip()
    libraries = {lib["namespace"]: lib for lib in read("metadata/manifest.json")["libraries"]}
    if local not in libraries or libraries.keys() - {local, "Qatlib"}:
        raise SystemExit("Unexpected Metadata library namespace")
    if libraries[local]["repository"] != "quantum-atlas-ai/" + local:
        raise SystemExit("Metadata repository differs from the local library")
    if any(lib["lean_toolchain"] != toolchain for lib in libraries.values()):
        raise SystemExit("Metadata toolchain differs from lean-toolchain")
    if "Qatlib" in libraries and libraries["Qatlib"]["commit"] != baseline["qatlib"]:
        raise SystemExit("Metadata Qatlib revision differs from the baseline")
    from verify_transfer import check_transfer
    check_transfer()
    reader = generate(root, check=True)
    print(f"METADATA_V4_OK papers={len(read('metadata/papers.json'))} reader_files={reader['files']}")


if __name__ == "__main__":
    main()
