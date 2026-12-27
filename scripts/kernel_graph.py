"""Only unique, source-bound declarations can supply direct atlas edges."""
from collections import defaultdict
import json
from pathlib import Path

def resolve(items, exports, curation):
    groups = defaultdict(list)
    for d in items:
        groups[d['fullName']].append(d)
    selected = {}
    for d in items:
        full = d['fullName']
        digest = d.get('fullSourceSha256')
        if len(groups[full]) != 1 or not digest or len(digest) != 64:
            continue
        c = curation.get(d['id'], {})
        current = c.get('fullName') == full and c.get('fullSourceSha256') == digest
        key = c.get('kernelName') if d.get('private') and current else full
        if d.get('private') and not (key and key.startswith('_private.') and key.endswith('.'+full)):
            continue
        rec = exports.get(key)
        if not rec or not ('/'+d['file']).endswith('/'+rec['module'].replace('.', '/')+'.lean'):
            continue
        if rec.get('sourceSha256') != digest and (rec.get('sourceSha256') or not current):
            continue
        kind = {'structure':'inductive','lemma':'theorem','abbrev':'def'}.get(d['kind'],d['kind'])
        if rec['kind'] == kind and bool(d.get('private')) == bool(rec.get('isPrivate')):
            selected[key] = (d,rec)
    for d in items:
        d['deps'] = []
        d['depEvidence'] = 'unresolved'
    for key,(d,r) in selected.items():
        d['depEvidence'] = 'kernel-direct'
        if r.get('sourceSha256'):
            d['kernelSourceSha256'] = r['sourceSha256']
            d['kernelAxioms'] = r['axioms']
        d['deps'] = sorted({selected[n][0]['id'] for n in r['typeDeps'] + r['proofDeps']
                            if n in selected and n != key})

def build_edges(rows, root):
    items = [d for d,_ in rows]
    exports = {}
    for file in sorted((root/'kernel-exports').glob('*.jsonl')):
        for line in file.read_text().splitlines():
            if line.startswith('{'):
                r = json.loads(line)
                name = r['name']
                exports[name] = r if exports.get(name,r) == r else None
    curation = {f.stem:json.loads(f.read_text()) for f in (root/'curation').glob('*.json')}
    resolve(items,exports,curation)
    return sum(len(d['deps']) for d in items)
