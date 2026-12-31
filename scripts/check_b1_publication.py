"""Audit all B1 publication receipts against the local Pages tree and pinned Lean files."""
from hashlib import sha256
import json
from pathlib import Path
import sys

def digest(file):
    return sha256(file.read_bytes()).hexdigest()

atlas = Path('data/proof-atlas')
queue = json.loads((atlas/'queue-items.json').read_text())
index = Path('rh-casu-casu.html').read_text()
rows = [d for d in queue['items'] if d['file'].startswith('docs/rh-green-v11-b1/')]
pages = set()
for row in rows:
    key = row['id']
    rec = json.loads((atlas/'curation'/(key+'.json')).read_text())
    assert row['complete'] and len(row['fields']) == 14 and all(row['fields'].values()), key
    assert rec['sourceCommit'] == queue['commit'], key
    assert rec['fullSourceSha256'] == digest(Path(sys.argv[1])/row['file']), key
    page = Path(rec['detailPage']['path'])
    assert f'href="{page}"' in index, page
    assert page not in pages, page
    pages.add(page)
    proof = rec['publicEvidence']
    assert proof['httpStatus'] == 200 and proof['url'].endswith('/'+str(page)), key
    assert proof['contentSha256'] == digest(page), page
    assert proof['assetHashes'] and all(digest(Path(p)) == h for p,h in proof['assetHashes'].items()), key
assert len(pages) == 111
print(f'B1: {len(pages)} distinct linked pages and matching source, HTML and asset hashes')
