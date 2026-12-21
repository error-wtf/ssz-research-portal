#!/usr/bin/env python3
"""Validate file hashes and provenance references that are locally resolvable."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
claims=json.loads((ROOT/"data/evidence-ledger.json").read_text())["claims"]
checked=0
referenced=0
for row in claims:
    assert len(row["source_sha256"])==64 and all(c in "0123456789abcdef" for c in row["source_sha256"]), row["id"]
    referenced+=1
    path=Path(row["source_document"])
    if path.is_file():
        assert hashlib.sha256(path.read_bytes()).hexdigest()==row["source_sha256"], row["id"]
        checked+=1
cert=json.loads((ROOT/"data/strong-field-certificates.json").read_text())
browser=ROOT/cert["provenance"]["browser_engine_path"]
assert hashlib.sha256(browser.read_bytes()).hexdigest()==cert["provenance"]["browser_engine_sha256"]
review_pins=0
curation_index=ROOT/"data/proof-atlas/curation-index.json"
if curation_index.is_file():
    entries=json.loads(curation_index.read_text()).get("items",[])
    for entry in entries:
        evidence=entry.get("reviewEvidence")
        if not evidence:
            continue
        rel=Path(evidence.get("path",""))
        assert not rel.is_absolute() and ".." not in rel.parts, entry["id"]
        path=(ROOT/rel).resolve()
        path.relative_to(ROOT.resolve())
        assert path.is_file(), f"{entry['id']}: missing review evidence {rel}"
        expected=evidence.get("sha256","")
        assert len(expected)==64 and all(c in "0123456789abcdef" for c in expected), entry["id"]
        actual=hashlib.sha256(path.read_bytes()).hexdigest()
        assert actual==expected, f"{entry['id']}: stale review evidence pin {expected} != {actual}"
        review_pins+=1
print(f"OK: {referenced} claim source hashes validated; {checked} source files directly resolvable in the publishable tree; browser-engine certificate verified; {review_pins} curation review-evidence pins validated")
