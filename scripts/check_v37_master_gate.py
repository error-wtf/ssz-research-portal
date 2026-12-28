#!/usr/bin/env python3
"""Automated integrity gate for data/v37-master/ and v37-master.html."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v37_master(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v37-master"
    require(vdir.is_dir(), "missing data/v37-master")
    pdfs = list(vdir.rglob("*.pdf"))
    require(not pdfs, f"forbidden PDFs inside data/v37-master: {[p.name for p in pdfs]}")

    sums = vdir / "V37_MASTER_SHA256SUMS"
    require(sums.is_file(), "missing V37_MASTER_SHA256SUMS")
    checked = 0
    listed = set()
    for line in sums.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split(None, 1)
        target = vdir / rel
        require(target.is_file(), f"missing checksum target: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        require(actual == expected, f"SHA-256 mismatch for {rel}")
        listed.add(rel)
        checked += 1

    actual_files = {
        p.relative_to(vdir).as_posix()
        for p in vdir.rglob("*")
        if p.is_file() and p.name != "V37_MASTER_SHA256SUMS"
    }
    require(listed == actual_files, f"checksum drift: unlisted={sorted(actual_files - listed)}")

    ver = json.loads((vdir / "V37_V47_VERIFICATION.json").read_text(encoding="utf-8"))
    require(ver["V38_V39_V46"]["V39_dynamic_obstruction_confirmed"] is True, "V46 dynamic obstruction must be flagged")
    require(ver["V44_V45_V47"]["V47_first_integral_dust_exact"] is True, "V47 dust integral must be verified")

    nanoda = json.loads((vdir / "NANODA_LIVE_REPLAY_REPORT.json").read_text(encoding="utf-8"))
    require(nanoda.get("permitted_axioms") == ["Classical.choice", "Quot.sound", "propext"], "unexpected axiom allowlist")
    require(len(nanoda.get("replays", [])) >= 5, "expected >=5 Nanoda-verified replay suites")

    rem = json.loads((vdir / "ARCHIVED_REMEDIATION_MANIFEST.json").read_text(encoding="utf-8"))
    require(rem.get("total_archived_remediation_repos") == 9, "expected 9 archived remediation repos")
    for r in rem["repos"]:
        pf = vdir / r["patch_file"]
        require(pf.is_file(), f"missing patch file {r['patch_file']}")
        require(hashlib.sha256(pf.read_bytes()).hexdigest() == r["patch_sha256"], f"patch hash mismatch {r['repository']}")

    page = (root / "v37-master.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Casu" in page, "human originators must be credited")
    require("Standalone Casu–Casu PTATG RH remains OPEN" in page, "standalone RH must stay marked OPEN")
    return {"checksums": checked, "nanoda_suites": len(nanoda["replays"]), "patches": len(rem["repos"])}


if __name__ == "__main__":
    stats = verify_v37_master(ROOT)
    print(f"V37_MASTER_GATE_OK checksums={stats['checksums']} nanoda={stats['nanoda_suites']} patches={stats['patches']}")
