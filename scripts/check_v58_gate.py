#!/usr/bin/env python3
"""Automated integrity gate for SSZ V58 + V58-V67 (v58.html + data/v56-v60/V58_*)."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v58(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v56-v60"
    h = json.loads((vdir / "V58_V67_PTATG_SCALE_ENERGY_RESULTS.json").read_text(encoding="utf-8"))["part_A_V58_V67_harmonic_dispersion"]
    require(h["laplacian_H4_zero"] is True, "V58-V67 ΔH4 must be zero")
    require(h["SO3_avg_o_h2_coeff"] == "-1/20", "V58-V67 SO(3) avg coeff drift")
    require(abs(h["platonic_averages_of_H4"]["icosahedron_N12"]) < 1e-12, "Icosahedron H4 avg must vanish")
    page = (root / "v58.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "V58 human authorship missing")
    require("128/135" in page, "V58 k=4 disproof norm missing")
    require("PARTIALLY_OBSTRUCTED / OPEN" in page, "V58 open status missing")
    return {"so3_coeff": h["SO3_avg_o_h2_coeff"]}


if __name__ == "__main__":
    s = verify_v58(ROOT)
    print(f"V58_GATE_OK so3_coeff={s['so3_coeff']}")
