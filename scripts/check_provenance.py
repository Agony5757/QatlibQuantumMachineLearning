"""Check the exact origin and namespace-only translation of the imported modules."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess


def digest(data):
    return sha256(data).hexdigest()


def main():
    source = json.loads(Path('workflow/source-provenance.json').read_text())
    namespace = 'QatlibQuantumMachineLearning'
    expected = {path.as_posix() for path in Path(namespace).rglob('*.lean')}
    checked = set()
    origin = Path('.lake/research-origin')
    for module, row in source['modules'].items():
        path = Path(*row['new_module'].split('.')).with_suffix('.lean')
        original = Path(*module.split('.')).with_suffix('.lean')
        if path.as_posix() not in expected:
            raise SystemExit(f'Unexpected provenance path: {path}')
        translation = row.get('translation_commit')
        if translation:
            subprocess.run(['git', 'merge-base', '--is-ancestor', translation, 'HEAD'], check=True)
            payload = subprocess.check_output(['git', 'show', f'{translation}:{path.as_posix()}'])
        else:
            payload = path.read_bytes()
        if digest(payload) != row['new_sha256']:
            raise SystemExit(f'Local source differs from the provenance record: {path}')
        origin_source = origin / original
        if origin.is_dir():
            base = origin_source.read_bytes()
            if digest(base) != row['old_sha256']:
                raise SystemExit(f'Research source digest differs: {original}')
            translated = base.replace(b'QuantumMachineLearning.', b'QatlibQuantumMachineLearning.')
            translated = translated.replace(b'.Papers.LearningExperiments21', b'.Papers.ExpLearnHuang21')
            translated = translated.replace(b'.Papers.InformationBounds21', b'.Papers.InfoLearnHKP21')
            if translated != payload:
                raise SystemExit(f'Unexpected proof or documentation change: {path}')
        checked.add(path.as_posix())
    if len(checked) != len(source['modules']):
        raise SystemExit('The provenance record contains repeated domain modules')
    if origin.is_dir():
        rev = subprocess.check_output(['git', '-C', origin, 'rev-parse', 'HEAD'], text=True).strip()
        if rev != source['commit']:
            raise SystemExit('Research checkout differs from the fixed source commit')
    print(f'QML_PROVENANCE_OK modules={len(checked)}')


if __name__ == '__main__':
    main()
