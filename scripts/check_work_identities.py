"""Check that a work groups two independent Paper records by bibliographic identity."""

import argparse
import json
from pathlib import Path


def read(path):
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference', type=Path, required=True)
    args = parser.parse_args()
    baseline = read(Path('workflow/baseline.json'))
    manifest = read(Path('metadata/manifest.json'))
    domain = manifest['libraries'][0]
    works = read(Path('workflow/work-identities.json'))['works']
    paper_paths = {p.as_posix() for p in Path('metadata/papers').glob('*.json')}
    seen = set()
    seen_paths = set()
    for work in works:
        central, local = work['implementations']
        path = local['paper_path']
        identities_match = (
            path in paper_paths and path not in seen_paths and
            central['paper_path'] == path and
            central['repository'] == baseline['reference_metadata']['repository'] and
            central['ref'] == baseline['reference_metadata']['tag'] and
            central['library'] == 'Qatlib' and
            local['library'] == domain['namespace'] and local['lean_commit'] == domain['commit']
        )
        if not identities_match:
            raise SystemExit(f'Invalid implementation identity for {work["id"]}')
        a, b = read(args.reference / path), read(Path(path))
        if any(a[key] != b[key] for key in ('arxiv_id', 'doi', 'authors', 'title')):
            raise SystemExit(f'Paper identity differs across implementations: {path}')
        identity = 'arxiv:' + b['arxiv_id']
        aliases = ['doi:' + b['doi'].casefold()]
        edition = b['arxiv_id'] + b['source']['version']
        if (work['id'] != identity or work['aliases'] != aliases or
                work['source_version'] != edition or
                a['source']['sha256'] != b['source']['sha256'] or
                work['source_sha256'] != b['source']['sha256'] or
                set([identity, *aliases]) & seen):
            raise SystemExit(f'Work identity, source version or DOI mismatch: {path}')
        seen.update([identity, *aliases])
        seen_paths.add(path)
    if seen_paths != paper_paths:
        raise SystemExit('Work registry does not cover all domain papers')
    print(f'QML_WORK_IDENTITIES_OK works={len(works)} implementations={2*len(works)}')


if __name__ == '__main__':
    main()
