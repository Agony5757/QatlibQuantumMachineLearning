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
    # Historical transfers have their own checked identity and evidence map.
    from verify_transfer import historical_papers
    transferred = historical_papers()
    if not transferred <= paper_paths:
        raise SystemExit("Missing transferred Paper record")
    paper_paths -= transferred
    central_index = read(args.reference / 'metadata/papers.json')
    seen = set()
    seen_paths = set()
    implementation_count = 0
    for work in works:
        implementations = work['implementations']
        implementation_count += len(implementations)
        local = implementations[-1]
        path = local['paper_path']
        if (not 1 <= len(implementations) <= 2 or path not in paper_paths or path in seen_paths or
                local['library'] != domain['namespace']):
            raise SystemExit(f'Invalid domain implementation for {work["id"]}')
        b = read(Path(path))
        allowed = {domain['commit'], *manifest.get('coverage_review_bases', [])}
        if local['lean_commit'] != b['coverage_review']['library_commit'] or local['lean_commit'] not in allowed:
            raise SystemExit(f'Invalid review revision for {work["id"]}')
        matching = [row for row in central_index.values()
                    if row.get('arxiv_id') == b['arxiv_id'] or
                    (b.get('doi') and row.get('doi','').casefold() == b['doi'].casefold())]
        if len(matching) != len(implementations) - 1:
            raise SystemExit(f'Central implementation count differs for {work["id"]}')
        if matching:
            central = implementations[0]
            if (central['paper_path'] != matching[0]['file'] or
                    central['repository'] != baseline['reference_metadata']['repository'] or
                    central['ref'] != baseline['reference_metadata']['tag'] or
                    central['library'] != 'Qatlib'):
                raise SystemExit(f'Invalid central implementation for {work["id"]}')
            a = read(args.reference / central['paper_path'])
            if (any(a.get(key) != b.get(key) for key in ('arxiv_id', 'doi', 'authors', 'title')) or
                    a['source']['sha256'] != b['source']['sha256']):
                raise SystemExit(f'Paper identity or fixed source differs across implementations: {path}')
        identity = 'arxiv:' + b['arxiv_id']
        aliases = ['doi:' + b['doi'].casefold()] if b.get('doi') else []
        edition = b['arxiv_id'] + b['source']['version']
        if (work['id'] != identity or work['aliases'] != aliases or
                work['source_version'] != edition or
                work['source_sha256'] != b['source']['sha256'] or
                set([identity, *aliases]) & seen):
            raise SystemExit(f'Work identity, source version or DOI mismatch: {path}')
        seen.update([identity, *aliases])
        seen_paths.add(path)
    if seen_paths != paper_paths:
        raise SystemExit('Work registry does not cover all domain papers')
    print(f'QML_WORK_IDENTITIES_OK works={len(works)} implementations={implementation_count}')


if __name__ == '__main__':
    main()
