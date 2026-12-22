#!/usr/bin/env python3
"""Item-specific binding verification for queue item a1-cc72d70ee8
(TotDeriv.a1 as indexed from eigen/ssz/Mathverify/E067B2A3Derivative.lean).

This unit shares the individual research page proofs/totderiv-a1-3195a7bc.html
with the sister item a1-3949f7f4d5 because the two source files are
byte-identical (cmp-verified). This script verifies the binding honestly and
reproducibly:

1. Byte-identity of eigen/ssz and projekte source files (hash + a1 line).
2. Declaration data in the domain index matches the actual file.
3. Curation record binding: sourceHash/fullSourceSha256 match the declaration;
   detailPage/proofPlayer/visualization anchors exist in the shared page;
   kernelEvidence/replayEvidence files exist and their pinned hashes match.
4. The shared page documents both paths and both queue item IDs.
5. publicEvidence consistency (when present): URL prefix, HTTP 200 semantics,
   contentSha256 equals the local page hash, sourceHash equals the declaration
   prefix, checkedAt parses as ISO-8601.

Usage: python3 scripts/verify_a1_cc72d70ee8_binding.py [OUT_JSON]
Exit code 0 iff all checks pass. The report is written to OUT_JSON (or stdout).
"""

import hashlib
import json
import sys
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
ITEM = "a1-cc72d70ee8"
SISTER = "a1-3949f7f4d5"
EIGEN_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
PROJ_REL = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
PAGE_REL = "proofs/totderiv-a1-3195a7bc.html"
FULL_HASH = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
PREFIX_HASH = "3195a7bce959c8f5"
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    checks = []

    def check(name, condition, detail=""):
        checks.append({"name": name, "ok": bool(condition), "detail": str(detail)})

    # 1. Byte-identity of the two source files.
    eigen = REPO / EIGEN_REL
    proj = REPO / PROJ_REL
    eigen_bytes = eigen.read_bytes()
    proj_bytes = proj.read_bytes()
    check("eigen/ssz file exists", eigen.is_file(), EIGEN_REL)
    check("byte-identical with projekte file (cmp)", eigen_bytes == proj_bytes)
    check("eigen/ssz sha256 equals pinned full hash", sha(eigen) == FULL_HASH, sha(eigen))
    eigen_lines = eigen_bytes.decode("utf-8").splitlines()
    proj_lines = proj_bytes.decode("utf-8").splitlines()
    a1_eigen = next(l for l in eigen_lines if l.startswith("noncomputable def a1"))
    a1_proj = next(l for l in proj_lines if l.startswith("noncomputable def a1"))
    check("a1 declaration line byte-identical in both files", a1_eigen == a1_proj, a1_eigen)
    check("a1 declaration is at line 99 in the eigen/ssz file",
          eigen_lines[98] == a1_eigen, f"line 99: {eigen_lines[98][:60]}")

    # 2. Declaration data in the domain index matches the actual file.
    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))

    def find_decl(o):
        if isinstance(o, dict):
            if o.get("id") == ITEM:
                return o
            for v in o.values():
                r = find_decl(v)
                if r:
                    return r
        elif isinstance(o, list):
            for v in o:
                r = find_decl(v)
                if r:
                    return r
        return None

    decl = find_decl(domain)
    check("declaration found in domain index", decl is not None)
    if decl:
        check("declaration file matches eigen/ssz path", decl.get("file") == EIGEN_REL, decl.get("file"))
        check("declaration line is 99", decl.get("line") == 99, decl.get("line"))
        check("declaration prefix hash matches", decl.get("sha256") == PREFIX_HASH, decl.get("sha256"))
        check("declaration full hash matches file", decl.get("fullSourceSha256") == FULL_HASH,
              decl.get("fullSourceSha256"))
        check("declaration full hash matches actual file", decl.get("fullSourceSha256") == sha(eigen))
        check("declaration URL points to eigen/ssz #L99",
              isinstance(decl.get("url"), str) and decl["url"].endswith(EIGEN_REL + "#L99"),
              decl.get("url"))

    # 3. Curation record binding.
    record_path = ROOT / "data/proof-atlas/curation" / f"{ITEM}.json"
    check("curation record exists", record_path.is_file(),
          str(record_path.relative_to(ROOT)) if record_path.is_file() else "missing")
    record = json.loads(record_path.read_text(encoding="utf-8")) if record_path.is_file() else {}
    if record:
        check("record id matches", record.get("id") == ITEM, record.get("id"))
        check("record sourceHash matches declaration prefix", record.get("sourceHash") == PREFIX_HASH,
              record.get("sourceHash"))
        check("record fullSourceSha256 matches declaration",
              record.get("fullSourceSha256") == (decl or {}).get("fullSourceSha256"),
              record.get("fullSourceSha256"))
        page = ROOT / PAGE_REL
        page_text = page.read_text(encoding="utf-8") if page.is_file() else ""
        for field, anchor in (("detailPage", "theorem-detail"),
                              ("proofPlayer", "proof-player"),
                              ("visualization", "visualization")):
            ref = record.get(field) or {}
            check(f"{field} references the shared page",
                  ref.get("path") == PAGE_REL, ref.get("path"))
            check(f"{field} anchor exists in the page",
                  bool(ref.get("anchor")) and f'id="{ref.get("anchor")}"' in page_text,
                  ref.get("anchor"))
        for field in ("kernelEvidence", "replayEvidence"):
            ev = record.get(field) or {}
            ev_path = ROOT / str(ev.get("path", ""))
            check(f"{field} file exists", ev_path.is_file(), ev.get("path"))
            if ev_path.is_file() and ev.get("sha256"):
                check(f"{field} pinned sha256 matches file", sha(ev_path) == ev.get("sha256"),
                      ev.get("sha256"))
        for sub in ("strictReplayExcerpt", "statementComparisonEntry"):
            ev = (record.get("replayEvidence") or {}).get(sub) or {}
            ev_path = ROOT / str(ev.get("path", ""))
            check(f"replayEvidence.{sub} file exists", ev_path.is_file(), ev.get("path"))
            if ev_path.is_file() and ev.get("sha256"):
                check(f"replayEvidence.{sub} pinned sha256 matches", sha(ev_path) == ev.get("sha256"))
        rev = record.get("review") or {}
        rev_path = ROOT / str(rev.get("evidence", ""))
        check("review status is verified", rev.get("status") == "verified", rev.get("status"))
        check("review evidence file exists", rev_path.is_file(), rev.get("evidence"))
        check("derivationVerified flag set", record.get("derivationVerified") is True)
        check("derivation has 6 non-empty steps",
              isinstance(record.get("derivation"), list) and len(record["derivation"]) == 6
              and all(isinstance(x, str) and x.strip() for x in record["derivation"]))
        check("explanation names the eigen/ssz path", EIGEN_REL in str(record.get("explanation", "")))
        check("sharedPageNote present", bool(str(record.get("sharedPageNote", "")).strip()))

        # 4. The shared page documents both paths and both item IDs.
        check("page documents the eigen/ssz path", EIGEN_REL in page_text)
        check("page documents the projekte path", PROJ_REL in page_text)
        check("page documents this item id", ITEM in page_text)
        check("page documents the sister item id", SISTER in page_text)

        # 5. publicEvidence consistency (when present).
        pe = record.get("publicEvidence")
        if pe:
            check("publicEvidence URL has public prefix",
                  isinstance(pe.get("url"), str) and pe["url"].startswith(PUBLIC_PREFIX), pe.get("url"))
            check("publicEvidence URL points to the shared page",
                  isinstance(pe.get("url"), str) and pe["url"].endswith(PAGE_REL), pe.get("url"))
            check("publicEvidence httpStatus is 200", pe.get("httpStatus") == 200, pe.get("httpStatus"))
            check("publicEvidence contentSha256 equals local page hash",
                  pe.get("contentSha256") == sha(ROOT / PAGE_REL), pe.get("contentSha256"))
            check("publicEvidence sourceHash equals declaration prefix",
                  pe.get("sourceHash") == PREFIX_HASH, pe.get("sourceHash"))
            try:
                datetime.fromisoformat(str(pe.get("checkedAt", "")).replace("Z", "+00:00"))
                iso_ok = True
            except ValueError:
                iso_ok = False
            check("publicEvidence checkedAt parses as ISO-8601", iso_ok, pe.get("checkedAt"))
        else:
            check("publicEvidence present (expected after public verification)", False,
                  "not yet registered")

    ok = all(c["ok"] for c in checks)
    report = {"item": ITEM, "ok": ok, "checks": checks,
              "passed": sum(1 for c in checks if c["ok"]), "total": len(checks)}
    text = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if out_path:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8")
    print(text)
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
