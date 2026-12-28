#!/usr/bin/env python3
"""Automated Scientific Integrity Gate for the Grand Audit & Reconstruction.

Fails CI if:
  1. Any PDF file exists inside data/grand-audit/.
  2. Any file checksum in data/grand-audit/AUDIT_SHA256SUMS fails or is missing.
  3. Any observation in ORIGINAL_OBSERVATION_MANIFEST.json lacks a DOI/archive URL
     or smuggles cosmological quasars (3C 273, 3C 279, PKS 1510-089) into empirical_cases.
  4. Synthetic controls appear inside empirical_cases.
  5. ANTI_CIRCULARITY_CERTIFICATE.json does not pass all checks.
  6. grand-audit-summary.json drifts from SSZ_GR_BLIND_COMPARISON.json.
  7. observations.html promotes 110/111 or 46/47 inside a `badge tested` element.
  8. Historical β=5/2 row in data/provenance.json is mislabeled β=1 or not marked FALSIFIED_WITHIN_SCOPE.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_root(root: Path = ROOT) -> dict:
    ga_dir = root / "data" / "grand-audit"
    require(ga_dir.is_dir(), "missing data/grand-audit directory")

    # 1. Zero PDFs in audit bundle
    pdfs = list(ga_dir.rglob("*.pdf"))
    require(not pdfs, f"forbidden PDFs inside data/grand-audit: {[p.name for p in pdfs]}")

    # 2. Verify AUDIT_SHA256SUMS
    sums_path = ga_dir / "AUDIT_SHA256SUMS"
    require(sums_path.is_file(), "missing data/grand-audit/AUDIT_SHA256SUMS")
    checked = 0
    listed_names = set()
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, name = line.split(None, 1)
        target = ga_dir / name
        require(target.is_file(), f"checksum file missing target: {name}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        require(actual == expected, f"SHA-256 mismatch for {name}: expected {expected[:12]} got {actual[:12]}")
        listed_names.add(name)
        checked += 1
    actual_names = {p.name for p in ga_dir.iterdir() if p.is_file() and p.name != "AUDIT_SHA256SUMS"}
    require(listed_names == actual_names, f"AUDIT_SHA256SUMS drift: unlisted={sorted(actual_names - listed_names)}")

    # 3 & 4. Observation manifest rules
    manifest = json.loads((ga_dir / "ORIGINAL_OBSERVATION_MANIFEST.json").read_text(encoding="utf-8"))
    require(manifest.get("synthetic_controls_in_empirical_manifest", -1) == 0,
            "synthetic controls must not be counted inside empirical manifest")
    forbidden_cosmo = {"3C 273", "3C 279", "PKS 1510-089", "3C273", "3C279", "PKS_1510-089"}
    for c in manifest.get("empirical_cases", []):
        oid = c.get("obs_id", "UNKNOWN")
        require(bool(c.get("doi") or c.get("archive_url")), f"{oid}: missing DOI and archive_url")
        require(bool(c.get("units")), f"{oid}: missing units")
        require(bool(c.get("input_independence_note")), f"{oid}: missing input_independence_note")
        require("synthetic" not in str(c.get("observable_type", "")).lower(), f"{oid}: synthetic type in empirical_cases")
        require("3 r_s" not in str(c.get("inputs", {}).get("r_emit_m", "")).lower(), f"{oid}: forced 3 r_s default radius")
        for tok in forbidden_cosmo:
            require(tok.lower() not in str(c.get("object", "")).lower(),
                    f"{oid}: cosmological quasar '{tok}' must stay quarantined, not in empirical_cases")

    # 5. Anti-circularity certificate
    anti = json.loads((ga_dir / "ANTI_CIRCULARITY_CERTIFICATE.json").read_text(encoding="utf-8"))
    require(anti.get("overall_anti_circularity_passed") is True, "anti-circularity overall flag is not True")
    checks = anti.get("checks", {})
    require(len(checks) >= 10, f"expected >=10 anti-circularity checks, got {len(checks)}")
    for k, v in checks.items():
        require(v.get("passed") is True, f"anti-circularity check failed: {k}")

    # 6. Summary matches blind comparison JSON
    summary = json.loads((ga_dir / "grand-audit-summary.json").read_text(encoding="utf-8"))
    blind = json.loads((ga_dir / "SSZ_GR_BLIND_COMPARISON.json").read_text(encoding="utf-8"))
    g3 = summary["generations"]["gen3_anti_circular_blind"]
    gr_s = blind["evaluations"]["GR_SCHWARZSCHILD_1PN"]["summary_headline_non_conditional"]
    m1_s = blind["evaluations"]["SSZ_M1_V32_V36"]["summary_headline_non_conditional"]
    hi_s = blind["evaluations"]["SSZ_HISTORICAL_AREAL"]["summary_headline_non_conditional"]
    require(g3["gr_headline_n"] == gr_s["n"], "summary gr_headline_n mismatch")
    require(math.isclose(g3["gr_headline_chi2"], gr_s["total_chi2"], rel_tol=1e-9), "summary gr_headline_chi2 mismatch")
    require(math.isclose(g3["m1_headline_chi2"], m1_s["total_chi2"], rel_tol=1e-9), "summary m1_headline_chi2 mismatch")
    require(math.isclose(g3["hist_headline_chi2"], hi_s["total_chi2"], rel_tol=1e-9), "summary hist_headline_chi2 mismatch")
    require(summary["generations"]["gen1_historical"]["status"] == "CONTAMINATED", "gen1 must be marked CONTAMINATED")
    require(summary["generations"]["gen2_corrected_no_leakage"]["status"] == "CONTAMINATED", "gen2 must be marked CONTAMINATED")
    require(summary["lean_verification"]["standalone_rh_status"] == "OPEN", "standalone RH must remain OPEN")

    # 7. observations.html must NOT present 110/111 or 46/47 inside a `badge tested` element
    obs_html = (root / "observations.html").read_text(encoding="utf-8")
    for m in re.finditer(r'class="badge tested"[^>]*>([^<]+)<', obs_html):
        txt = m.group(1)
        require(not re.search(r"110/111|46/47|66/67|99\.1%|97\.9%|98\.5%", txt),
                f"contaminated claim promoted as tested badge in observations.html: {txt}")

    # 8. data/provenance.json must explicitly mark historical beta=5/2 as FALSIFIED_WITHIN_SCOPE
    prov = json.loads((root / "data" / "provenance.json").read_text(encoding="utf-8"))
    hist_chains = [ch for ch in prov.get("chains", []) if "5/2" in str(ch.get("formula", ""))]
    require(len(hist_chains) >= 1, "data/provenance.json missing explicit historical beta=5/2 chain")
    for ch in hist_chains:
        require(ch.get("status") == "FALSIFIED_WITHIN_SCOPE",
                f"historical beta=5/2 chain must be FALSIFIED_WITHIN_SCOPE, got {ch.get('status')}")

    return {"checksums_verified": checked, "empirical_cases": len(manifest["empirical_cases"]), "anti_circ_checks": len(checks)}


def main() -> int:
    stats = verify_root(ROOT)
    print(
        f"GRAND_AUDIT_GATE_OK checksums={stats['checksums_verified']} "
        f"empirical={stats['empirical_cases']} anti_circ={stats['anti_circ_checks']}"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"GRAND_AUDIT_GATE_FAILED {exc}", file=sys.stderr)
        sys.exit(1)
