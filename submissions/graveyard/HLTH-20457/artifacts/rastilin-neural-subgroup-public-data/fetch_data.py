"""Fetch public data and source documentation; pin bytes for offline reproduction."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import time
import urllib.request

ROOT = Path(__file__).resolve().parent
COMMIT = '0b327e6689ed971478e4a0223e52259345e09987'
GITHUB = f'https://raw.githubusercontent.com/orssatto/PICs-sarcopenia/{COMMIT}/'
SOURCES = {
    'jci_data.xlsx': ('https://dm5migu4zj3pb.cloudfront.net/manuscripts/190000/190646/JCI190646.sdval.xlsx', True),
    'jci_supplement.pdf': ('https://dm5migu4zj3pb.cloudfront.net/manuscripts/190000/190646/JCI190646.sd.pdf', True),
    'jci_article.xml': ('https://www.ebi.ac.uk/europepmc/webservices/rest/PMC13528926/fullTextXML', True),
    'pics_data.xlsx': (GITHUB + 'dataset_github.xlsx', True),
    'pics_main.R': (GITHUB + 'Script%20-%20main%20models%20-%20github.R', True),
    'pics_function.R': (GITHUB + 'Script%20-%20models%20delta%20f%20vs%20function%20-%20github.R', True),
    'pics_characteristics.R': (GITHUB + 'Script%20-%20participant%20characteristics%20-%20github.R', True),
    'pics_article.xml': ('https://www.ebi.ac.uk/europepmc/webservices/rest/PMC12647921/fullTextXML', False),
    'sarto_counterevidence.xml': ('https://www.ebi.ac.uk/europepmc/webservices/rest/PMC11446718/fullTextXML', False),
    'excitability_intervention.html': ('https://pmc.ncbi.nlm.nih.gov/articles/PMC12181463/', False),
    'excitability_supplement.docx': ('https://media.springernature.com/full/springer-static/MediaObjects/11357_2025_1519_MOESM1_ESM.docx', False),
}


def fetch(item):
    name, (url, required) = item
    path = ROOT / 'data' / name
    if not path.exists():
        failure = None
        for attempt in range(3):
            try:
                request = urllib.request.Request(url, headers={'User-Agent': 'HLTH20457-public-research/1.0'})
                with urllib.request.urlopen(request, timeout=40) as response:
                    body = response.read(30_000_001)
                if len(body) > 30_000_000:
                    raise ValueError('Source exceeds bounded download size')
                if name.endswith(('.xlsx', '.docx')) and not body.startswith(b'PK'):
                    raise ValueError('Expected Office ZIP file')
                if name.endswith('.pdf') and not body.startswith(b'%PDF'):
                    raise ValueError('Expected PDF file')
                if name.endswith('.xml') and b'<article' not in body:
                    raise ValueError('Expected article XML')
                if name.endswith('.html') and b'Checking your browser' in body:
                    raise ValueError('Browser challenge, not article text')
                path.write_bytes(body)
                break
            except Exception as error:
                failure = f'{type(error).__name__}: {error}'
                if attempt < 2:
                    time.sleep(1)
        if not path.exists():
            return {'file': f'data/{name}', 'url': url, 'required': required, 'error': failure}
    body = path.read_bytes()
    record = {'file': f'data/{name}', 'url': url, 'required': required,
              'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
              'fetched_at_utc': datetime.now(timezone.utc).isoformat()}
    print(f'{name}: {len(body):,} bytes', flush=True)
    return record


def main():
    (ROOT / 'data').mkdir(exist_ok=True)
    path = ROOT / 'data_manifest.json'
    previous = json.loads(path.read_text()) if path.exists() else {'inputs': []}
    old = {row['file']: row for row in previous['inputs']}
    with ThreadPoolExecutor(max_workers=4) as pool:
        records = list(pool.map(fetch, SOURCES.items()))
    for row in records:
        before = old.get(row['file'])
        if before and 'sha256' in before:
            if row.get('sha256') != before['sha256']:
                raise ValueError(f"Pinned input changed: {row['file']}")
            row['fetched_at_utc'] = before['fetched_at_utc']
    path.write_text(json.dumps({'github_commit': COMMIT, 'inputs': records}, indent=2)+'\n', encoding='utf-8')
    failures = [row for row in records if 'error' in row]
    for row in failures:
        print(json.dumps(row), flush=True)
    if any(row['required'] for row in failures):
        raise RuntimeError('Required source unavailable; inspect manifest')


if __name__ == '__main__':
    main()
