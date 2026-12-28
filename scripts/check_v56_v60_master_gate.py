#!/usr/bin/env python3
"""Master integrity gate for SSZ V56-V60 + V61-V70 + PTATG IX-X (data/v56-v60/ + 6 pages)."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.check_v56_gate import require, verify_v56
from scripts.check_v57_gate import verify_v57
from scripts.check_v58_gate import verify_v58
from scripts.check_v59_gate import verify_v59
from scripts.check_v60_gate import verify_v60


def verify_v56_v60_master(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v56-v60"
    require(vdir.is_dir(), "missing data/v56-v60")
    pdfs = list(vdir.rglob("*.pdf"))
    require(not pdfs, f"forbidden PDFs inside data/v56-v60: {[p.name for p in pdfs]}")

    sums = vdir / "V56_V60_SHA256SUMS"
    require(sums.is_file(), "missing V56_V60_SHA256SUMS")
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
        if p.is_file() and p.name != "V56_V60_SHA256SUMS"
    }
    require(listed == actual_files, f"V56-V60 checksum drift: unlisted={sorted(actual_files - listed)}")

    nano = json.loads((vdir / "V56_V60_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(nano.get("permitted_axioms") == ["Classical.choice", "Quot.sound", "propext"], "axiom allowlist drift")
    require(nano.get("module_count") == 36, f"expected 36 modules, got {nano.get('module_count')}")
    require(nano.get("status") == "PASS_BOTH_NANODA_BINARIES", "dual Nanoda PASS required")
    require(nano.get("nanoda_stdout_identical") is True, "dual Nanoda stdout must be identical")
    thms = nano.get("theorems", [])
    require("SSZ.V56V60.Consolidated.v56_v60_honest_open_obligations" in thms, "missing master honesty theorem")
    require("PTATG.StandaloneRH.ptatg_ix_x_standalone_rh_remains_open" in thms, "missing PTATG IX-X honesty theorem")

    hub = (root / "v56-v60.html").read_text(encoding="utf-8")
    require("Carmen Casu" in hub and "Lino Philipp Casu" in hub, "hub human authorship missing")
    require("Standalone Casu–Casu PTATG RH remains OPEN" in hub, "hub standalone RH OPEN statement missing")

    verify_v56(root)
    verify_v57(root)
    verify_v58(root)
    verify_v59(root)
    verify_v60(root)
    return {"checksums": checked, "modules": nano["module_count"], "theorems": nano["theorem_count"]}


if __name__ == "__main__":
    st = verify_v56_v60_master(ROOT)
    print(f"V56_V60_MASTER_GATE_OK checksums={st['checksums']} modules={st['modules']} theorems={st['theorems']}")
