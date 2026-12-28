#!/usr/bin/env python3
"""Automated integrity & anti-circularity gate for PTATG XI-XXXII & SSZ Relational Memory."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_ptatg_xi_xxxii(root: Path = ROOT) -> dict:
    ddir = root / "data" / "ptatg-xi-xxxii"
    require(ddir.is_dir(), "Missing data/ptatg-xi-xxxii")
    pdfs = list(ddir.rglob("*.pdf"))
    require(not pdfs, f"Forbidden PDF in data/ptatg-xi-xxxii: {pdfs}")

    # Verify SHA-256 manifest
    sums_path = ddir / "PTATG_XI_XXXII_SHA256SUMS"
    require(sums_path.is_file(), "Missing PTATG_XI_XXXII_SHA256SUMS")
    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected_sha, rel = line.split(None, 1)
        fp = ddir / rel.strip()
        require(fp.is_file(), f"Missing hashed file {fp}")
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        require(actual == expected_sha, f"SHA-256 mismatch for {rel}: {actual} != {expected_sha}")
        checked += 1
    require(checked >= 7, f"Too few manifest entries: {checked}")

    # Verify scientific honesty & numerical checks
    res = json.loads((ddir / "PTATG_XI_XXXII_RESULTS.json").read_text(encoding="utf-8"))
    st = res["status_ledger"]
    require(st["standalone_casu_casu_ptatg_rh"] == "OPEN", "Standalone PTATG RH must remain OPEN")
    require(st["low_frequency_producer"] == "OPEN", "Low-frequency producer must remain OPEN")
    require(st["unconditional_volterra_stability_producer"] == "OPEN", "Volterra stability producer must remain OPEN")
    require(res["ptatg_xxxi_xxxii"]["dirichlet_conv_verified_n_up_to"] == 500, "Dirichlet conv count mismatch")
    require(res["ptatg_xxxi_xxxii"]["max_volterra_abs_err"] < 1e-11, "Volterra residual too large")
    require(
        max(r["abs_diff"] for r in res["ptatg_xxxi_xxxii"]["laplace_K_eq_eta_over_1pz"]) < 1e-30,
        "Laplace K(z) precision drift",
    )
    require(res["ptatg_xiv"]["von_mangoldt_recursion_checks"], "Missing von Mangoldt checks")
    require(
        max(r["abs_err"] for r in res["ptatg_xiv"]["von_mangoldt_recursion_checks"]) < 1e-11,
        "von Mangoldt recursion residual too large",
    )

    # Verify dual-Nanoda receipt
    rep = json.loads((ddir / "PTATG_XI_XXXII_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(rep["status"] == "PASS_BOTH_NANODA_BINARIES", "Nanoda status must be PASS_BOTH_NANODA_BINARIES")
    require(rep["nanoda_stdout_identical"] is True, "Dual Nanoda stdout must be byte-identical")
    require(set(rep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Unpermitted axiom")
    require(rep["human_authors"] == ["Carmen Casu", "Lino Philipp Casu"], "Human authors mismatch")
    require(rep["module_count"] == 5 and rep["theorem_count"] >= 20, "Unexpected Lean module/theorem count")

    # Verify HTML page invariants
    page = (root / "ptatg-xi-xxxii.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "Missing human authorship on ptatg-xi-xxxii.html")
    require("Standalone Casu–Casu PTATG RH: OPEN" in page, "Missing OPEN badge on ptatg-xi-xxxii.html")
    require("55e7c15" in page, "Missing hybrid RH 55e7c15 separation on ptatg-xi-xxxii.html")
    return {"checked_files": checked, "theorems": rep["theorem_count"], "volterra_err": res["ptatg_xxxi_xxxii"]["max_volterra_abs_err"]}


if __name__ == "__main__":
    s = verify_ptatg_xi_xxxii(ROOT)
    print(f"PTATG_XI_XXXII_GATE_OK files={s['checked_files']} theorems={s['theorems']} volterra_err={s['volterra_err']:.2e}")
