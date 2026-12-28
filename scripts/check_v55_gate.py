#!/usr/bin/env python3
"""Automated integrity gate for data/v55/ and v55.html."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v55(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v55"
    require(vdir.is_dir(), "missing data/v55")
    pdfs = list(vdir.rglob("*.pdf"))
    require(not pdfs, f"forbidden PDFs inside data/v55: {[p.name for p in pdfs]}")

    sums = vdir / "V55_SHA256SUMS"
    require(sums.is_file(), "missing V55_SHA256SUMS")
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
        if p.is_file() and p.name != "V55_SHA256SUMS"
    }
    require(listed == actual_files, f"V55 checksum drift: unlisted={sorted(actual_files - listed)}")

    v51 = json.loads((vdir / "V51_COVARIANT_ACTION_RESULTS.json").read_text(encoding="utf-8"))
    require(v51["section_1_exponential_metric"]["harmonic_W4_0_limit"]["sigma_exact"] == -1, "V51 sigma_exact drift")
    require(v51["section_1b_exact_V33_scalar_action_and_EH_residual"]["EL_curved_matches_V33_EXACTLY"] is True, "V51 EL drift")

    v52 = json.loads((vdir / "V52_PSR_J0737_TWOBODY_RESULTS.json").read_text(encoding="utf-8"))
    require(v52["exact_testmass_2PN_quadrature_verification"]["delta_c0_M1_minus_GR"] == "1/3", "V52 dc0 drift")
    require(v52["exact_testmass_2PN_quadrature_verification"]["delta_c1_M1_minus_GR"] == "1/12", "V52 dc1 drift")

    v53 = json.loads((vdir / "V53_UNIVERSAL_SCALE_RESULTS.json").read_text(encoding="utf-8"))
    require(v53["SgrA_M87_fixed_ell0_test"]["if_M87_on_Lstar_then_SgrA"]["reaches_photon_ring"] is False, "V53 super-crit drift")

    v54 = json.loads((vdir / "V54_RAW_DATA_LIKELIHOOD_RESULTS.json").read_text(encoding="utf-8"))
    require("1,581,519" in v54["NICER_PSR_J0030_raytraced_2spot"]["source"], "V54 photon count drift")

    v55 = json.loads((vdir / "V55_PTATG_BARRIER_RESULTS.json").read_text(encoding="utf-8"))
    require(v55.get("standalone_RH_status") == "OPEN", "V55 standalone RH must stay OPEN")

    nano = json.loads((vdir / "V51_V55_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(nano.get("permitted_axioms") == ["Classical.choice", "Quot.sound", "propext"], "V55 axiom allowlist drift")
    require(nano.get("theorem_count") == 8, "V55 expected 8 theorems")
    require(nano.get("status") == "PASS_BOTH_NANODA_BINARIES", "V55 dual Nanoda status required")
    require("SSZ.V51V55.v55_post_v50_five_frontiers_not_closed" in nano.get("theorems", []), "missing honesty theorem")

    page = (root / "v55.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Casu" in page, "human originators must be credited")
    require("Standalone Casu–Casu PTATG RH remains OPEN" in page, "standalone RH must remain OPEN")
    return {"checksums": checked, "theorems_v51_v55": nano["theorem_count"]}


if __name__ == "__main__":
    stats = verify_v55(ROOT)
    print(f"V55_GATE_OK checksums={stats['checksums']} theorems_v51_v55={stats['theorems_v51_v55']}")
