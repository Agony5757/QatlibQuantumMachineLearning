"""Export the domain inventory through the pinned qatlib-metadata tools."""

import argparse
import json
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import subprocess


NAMESPACE = 'QatlibQuantumMachineLearning'
SCHEMA_DIR = Path('metadata/schemas/v4')

from check import IMPORT


def adapt_schema(value):
    if isinstance(value, list):
        return [adapt_schema(child) for child in value]
    if not isinstance(value, dict):
        return value
    result = {key: adapt_schema(child) for key, child in value.items()}
    if result.get('enum') in (['Qatlib', 'QatlibDev'], ['QatlibDev', 'Qatlib']):
        result['enum'] = [*result['enum'], NAMESPACE]
    if isinstance(result.get('pattern'), str):
        for original in ('(Qatlib|QatlibDev)', '(QatlibDev|Qatlib)'):
            result['pattern'] = result['pattern'].replace(original, original[:-1] + '|' + NAMESPACE + ')')
    return result


def _read(path):
    return json.loads(Path(path).read_text())


def verify_retained_reviews(compiled):
    from qatlib_metadata.common import registry_map

    manifest = _read("metadata/manifest.json")
    bases = set(manifest.get("coverage_review_bases", []))
    if not bases:
        return
    receipt_path = Path("metadata/transition.json")
    if sha256(receipt_path.read_bytes()).hexdigest() != manifest["transition_sha256"]:
        raise SystemExit("Metadata transition receipt digest differs from the manifest")
    receipt = _read(receipt_path)
    expected_code = next(lib["commit"] for lib in manifest["libraries"] if lib["namespace"] == NAMESPACE)
    if receipt["candidate_library_commit"] != expected_code:
        raise SystemExit("Transition receipt is for a different Lean snapshot")

    @lru_cache(maxsize=None)
    def previous(path):
        return subprocess.check_output(["git", "show", f"{receipt['base_metadata_commit']}:{path}"])

    @lru_cache(maxsize=None)
    def identical_source_closure(path):
        # The printed type can change when an unrelated FQN adds a shorter
        # name in the export environment. Compilation of the source module,
        # however, only sees its own import closure and fixed build settings.
        local = Path(path)
        if not local.is_file() or local.read_bytes() != previous(path):
            return False
        return all(identical_source_closure(dep.replace(".", "/") + ".lean")
                   for dep in IMPORT.findall(local.read_text())
                   if dep.startswith(NAMESPACE + "."))

    fixed_build_inputs = all(Path(path).read_bytes() == previous(path)
                             for path in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
    previous_theorems = json.loads(previous("metadata/theorems.json"))
    declarations, _ = registry_map(compiled)
    from verify_transfer import check_transfer
    transferred = {row["paper"]: row["target_review_commit"] for row in check_transfer()["papers"].values()}
    reused = {}
    printed_changes = set()
    for path in sorted(Path("metadata/papers").glob("*.json")):
        paper = _read(path)
        review = paper["coverage_review"]["library_commit"]
        if review == transferred.get(paper["id"]):
            continue
        if review not in bases:
            continue
        data = path.read_bytes()
        if data != previous(path):
            raise SystemExit(f"{path}: changed record cannot keep its historical review")
        for binding in paper["theorem_bindings"]:
            fqn = binding["fqn"]
            old = previous_theorems[fqn]
            new = declarations.get(fqn)
            if new is None or new["file"] != old["file"] or new["module"] != old["module"]:
                raise SystemExit(f"{path}: changed Lean binding requires review: {fqn}")
            if new["statement"] != old["statement"]:
                if not fixed_build_inputs or not identical_source_closure(new["file"]):
                    raise SystemExit(f"{path}: changed Lean binding requires review: {fqn}")
                printed_changes.add(fqn)
        reused[paper["id"]] = sha256(data).hexdigest()
    if reused != receipt["retained_papers"]:
        raise SystemExit("Transition receipt does not match the retained Paper records")
    print(f"METADATA_RETAINED_REVIEWS_OK papers={len(reused)} unchanged_source_reprints={len(printed_changes)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference', required=True, type=Path)
    parser.add_argument('--artifacts', type=Path, default=Path('.lake/build/lib/lean'))
    parser.add_argument('--lean-path', action='append', type=Path, default=[])
    parser.add_argument('--registry-only', action='store_true')
    args = parser.parse_args()

    root = Path.cwd()
    reference = args.reference.resolve()
    pin = json.loads(Path('workflow/baseline.json').read_text())['reference_metadata']['commit']
    pin_from_git = subprocess.check_output(['git', '-C', reference, 'rev-parse', 'HEAD'], text=True).strip()
    if pin_from_git != pin:
        raise SystemExit(f'Metadata tools {pin_from_git} do not match the pinned revision {pin}')

    import sys
    sys.path.insert(0, str(reference / 'python'))
    from qatlib_metadata.cli import registry_file
    from qatlib_metadata.common import atomic_write, read_json
    from qatlib_metadata.declarations import build_declaration_registry
    from qatlib_metadata.indexes import write_indexes
    from verify_transfer import validate_export, with_shared
    from qatlib_metadata.web_reader import generate

    for path in sorted((reference / SCHEMA_DIR).glob('*.schema.json')):
        atomic_write(SCHEMA_DIR / path.name, adapt_schema(read_json(path)))

    code_commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    out = Path('.lake/metadata/declarations.jsonl')
    out.parent.mkdir(parents=True, exist_ok=True)
    dependencies = sorted(Path('.lake/packages').glob('*/.lake/build/lib/lean'))
    build_declaration_registry(root, args.artifacts, sorted(Path(NAMESPACE).rglob('*.lean')),
        namespace=NAMESPACE, commit=code_commit, out=out,
        extra_lean_paths=[*dependencies, *args.lean_path])
    if not args.registry_only:
        registry = with_shared(registry_file(out), reference)
        upstream_path = Path('metadata/upstream.json')
        if upstream_path.is_file() and _read(upstream_path):
            from upstream_metadata import export_upstream

            upstream = export_upstream(
                reference,
                _read('workflow/baseline.json'),
                _read('lake-manifest.json'),
                _read('metadata/manifest.json'),
                _read(upstream_path),
                [*dependencies, *args.lean_path],
            )
            for key in ('declarations', 'modules'):
                registry[key].extend(upstream[key])
        verify_retained_reviews(registry)
        write_indexes(root, registry)
        findings = validate_export(root, registry)
        if findings:
            raise SystemExit('\n'.join(str(finding) for finding in findings))
        reader = generate(root)
        print('QML_METADATA_V4_OK')
        print(f'QML_METADATA_READER_OK files={reader["files"]} bytes={reader["bytes"]}')


if __name__ == '__main__':
    main()
