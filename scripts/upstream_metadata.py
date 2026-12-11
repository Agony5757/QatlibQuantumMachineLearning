"""Validate the public declarations exposed by this library's upstream Qatlib wrappers."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess

from qatlib_metadata.cli import registry_file
from qatlib_metadata.common import registry_map
from qatlib_metadata.declarations import build_declaration_registry
from qatlib_metadata.store import MetadataStore

QUALIFIED = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
DIGEST = re.compile(r"[0-9a-f]{64}")
NAMESPACE = "QatlibQuantumMachineLearning"
DEPENDENCY = "Qatlib"


def module_path(root, module, namespace):
    if not isinstance(module, str) or not QUALIFIED.fullmatch(module) or not module.startswith(namespace + "."):
        raise ValueError(f"invalid {namespace} module name: {module}")
    path = Path(*module.split(".")).with_suffix(".lean")
    if not (root / path).resolve().is_relative_to(root.resolve()):
        raise ValueError(f"module escapes the checkout: {module}")
    return path


def dependency_pin(lock, baseline, manifest, official):
    pinned = [p for p in lock["packages"] if p["name"] == DEPENDENCY and not p["inherited"]]
    published = [x for x in official["libraries"] if x["namespace"] == DEPENDENCY]
    declared = [x for x in manifest["libraries"] if x["namespace"] == DEPENDENCY]
    if len(pinned) != 1 or len(published) != 1 or declared != published:
        raise ValueError("library declarations do not identify one published Qatlib revision")
    if not baseline["qatlib"] == pinned[0]["rev"] == published[0]["commit"]:
        raise ValueError("Qatlib pin differs across Lake, the baseline and Metadata")
    if pinned[0]["url"].rstrip("/").removesuffix(".git").lower() != (
        "https://github.com/" + published[0]["repository"].lower()
    ):
        raise ValueError("Qatlib package URL differs from its published repository")
    return pinned[0]["rev"]


def verify_declarations(compiled, expected, store):
    missing = set(expected) - set(compiled)
    if missing:
        raise ValueError(f"compiled upstream theorem inventory missing declared wrappers: {sorted(missing)}")
    for fqn, (module, path, digest) in expected.items():
        actual = compiled[fqn]
        published = store.theorem(fqn)
        if not published or any(
            row["module"] != module or row["file"] != path or
            sha256(row["statement"].encode()).hexdigest() != digest
            for row in (actual, published)
        ) or published["statement_sha256"] != digest:
            raise ValueError(f"upstream module, source path or declaration differs: {fqn}")


def export_upstream(reference, baseline, lock, manifest, bindings, extra_paths):
    root = Path.cwd()
    checkout = root / ".lake/packages" / DEPENDENCY
    store = MetadataStore.open(reference, {
        "metadata_commit": baseline["reference_metadata"]["commit"], "public_commit": baseline["qatlib"],
    })
    commit = dependency_pin(lock, baseline, manifest, store.manifest())
    actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if actual != commit:
        raise ValueError("compiled Qatlib checkout does not match the publication pin")

    modules = set()
    expected = {}
    for record in bindings:
        module = record["module"]
        wrapper = record["wrapper"]
        source = module_path(checkout, module, DEPENDENCY)
        exported = root / module_path(root, wrapper, NAMESPACE)
        if module in modules or not record["theorems"]:
            raise ValueError(f"duplicate or empty upstream wrapper: {module}")
        if f"public import {module}" not in exported.read_text().splitlines():
            raise ValueError(f"wrapper does not publicly import {module}: {wrapper}")
        modules.add(module)
        for fqn, digest in record["theorems"].items():
            if (fqn in expected or not QUALIFIED.fullmatch(fqn) or
                not fqn.startswith(DEPENDENCY + ".") or not DIGEST.fullmatch(digest)):
                raise ValueError(f"invalid or duplicate upstream declaration: {fqn}")
            expected[fqn] = module, source.as_posix(), digest

    out = root / ".lake/metadata/upstream.jsonl"
    build_declaration_registry(checkout, checkout / ".lake/build/lib/lean",
        sorted({path for _, path, _ in expected.values()}), namespace=DEPENDENCY,
        commit=commit, out=out, extra_lean_paths=extra_paths)
    registry = registry_file(out)
    declarations, _ = registry_map(registry)
    verify_declarations(declarations, expected, store)
    registry["declarations"] = [row for row in registry["declarations"] if row["fqn"] in expected]
    print(f"METADATA_UPSTREAM_OK modules={len(modules)} declarations={len(registry['declarations'])}")
    return registry
