#!/usr/bin/env python3
"""Automated integrity gate for SSZ V60 + PTATG IX-X (v60.html + PTATG JSON honesty)."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v60(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v56-v60"
    ix = json.loads((vdir / "PTATG_IX_X_RESULTS.json").read_text(encoding="utf-8"))
    require(ix["honest_status"]["standalone_PTATG_RH"] == "OPEN", "PTATG IX-X standalone RH must remain OPEN")
    require(ix["IX_3_primitive_gcd_check_N1000"]["rel_err"] < 1e-12, "PTATG IX.3 GCD reduction drift")
    require(ix["IX_5_plancherel_check_N200"]["rel_err"] < 1e-4, "PTATG IX.5 Plancherel drift")
    se = json.loads((vdir / "V58_V67_PTATG_SCALE_ENERGY_RESULTS.json").read_text(encoding="utf-8"))["part_B_to_G_PTATG_scale_energy"]
    require(se["honest_status"]["standalone_PTATG_RH"] == "OPEN", "Scale-energy standalone RH must remain OPEN")
    require(se["liouville_convolution_verification"]["max_full_conv_err"] == 0, "Liouville conv must be exact")
    page = (root / "v60.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "V60 human authorship missing")
    require("Standalone Casu–Casu PTATG RH: OPEN" in page, "V60 standalone RH OPEN badge missing")
    require("55e7c15" in page, "V60 hybrid RH 55e7c15 separation missing")
    return {"gcd_rel_err": ix["IX_3_primitive_gcd_check_N1000"]["rel_err"]}


if __name__ == "__main__":
    s = verify_v60(ROOT)
    print(f"V60_GATE_OK gcd_rel_err={s['gcd_rel_err']:.2e}")
