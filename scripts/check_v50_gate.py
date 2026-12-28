#!/usr/bin/env python3
"""Automated integrity gate for data/v50/ and v50.html."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v50(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v50"
    require(vdir.is_dir(), "missing data/v50")
    pdfs = list(vdir.rglob("*.pdf"))
    require(not pdfs, f"forbidden PDFs inside data/v50: {[p.name for p in pdfs]}")

    sums = vdir / "V50_SHA256SUMS"
    require(sums.is_file(), "missing V50_SHA256SUMS")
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
        if p.is_file() and p.name != "V50_SHA256SUMS"
    }
    require(listed == actual_files, f"V50 checksum drift: unlisted={sorted(actual_files - listed)}")

    res = json.loads((vdir / "V42_V50_RESULTS.json").read_text(encoding="utf-8"))
    require(len(res["V42_V43"]["families"]) == 4, "expected 4 lambda families")
    require(abs(res["V48_Fisher_Programs"]["prompt_illustration_check"]["N_eff"] - 25.0 / 6.0) < 1e-9, "Fisher N_eff drift")
    require(res["V47_Cosmology"]["z_bounce_max"] > 3.0, "V47 bounce missing")

    nano = json.loads((vdir / "V37_V50_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(nano.get("permitted_axioms") == ["Classical.choice", "Quot.sound", "propext"], "unexpected axiom allowlist")
    require(nano.get("theorem_count_v37_v50") == 46, "expected 46 verified V37-V50 theorems")
    require("v50_not_yet_fully_closed" in json.dumps(nano), "missing honesty invariant v50_not_yet_fully_closed")

    page = (root / "v50.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Casu" in page, "human originators must be credited")
    require("Standalone Casu–Casu PTATG RH remains OPEN" in page, "standalone RH must remain OPEN")
    return {"checksums": checked, "theorems_v37_v50": nano["theorem_count_v37_v50"]}


if __name__ == "__main__":
    stats = verify_v50(ROOT)
    print(f"V50_GATE_OK checksums={stats['checksums']} theorems_v37_v50={stats['theorems_v37_v50']}")
