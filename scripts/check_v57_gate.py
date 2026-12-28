#!/usr/bin/env python3
"""Automated integrity gate for SSZ V57 (v57.html + data/v56-v60/V57_TWOBODY_RESULTS.json)."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v57(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v56-v60"
    res = json.loads((vdir / "V57_TWOBODY_RESULTS.json").read_text(encoding="utf-8"))
    require(res.get("zero_c_nu_fitting") is True, "V57 zero_c_nu_fitting must be True")
    s4 = res["section_4_psr_j0737_pk_budget_and_covariance"]
    ratio = s4["eos_degeneracy_and_jacobian"]["LT_span_AP4_to_MPA1_over_M1_tm_2PN"]
    require(ratio > 5.9, f"V57 EOS LT dominance ratio unexpected: {ratio}")
    page = (root / "v57.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "V57 human authorship missing")
    require("PARTIALLY_SOLVED / OPEN" in page, "V57 open status missing")
    require("631π/64" in page, "V57 exact 4PM null delta 631π/64 missing")
    return {"eos_lt_ratio": ratio}


if __name__ == "__main__":
    s = verify_v57(ROOT)
    print(f"V57_GATE_OK eos_lt_ratio={s['eos_lt_ratio']:.2f}")
