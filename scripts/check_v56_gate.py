#!/usr/bin/env python3
"""Automated integrity gate for SSZ V56 (v56.html + data/v56-v60/V56_*)."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v56(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v56-v60"
    res = json.loads((vdir / "V56_COVARIANT_ACTION_RESULTS.json").read_text(encoding="utf-8"))
    ce = json.loads((vdir / "V56_COUNTEREXAMPLES.json").read_text(encoding="utf-8"))
    require(res["honest_status"]["unified_covariant_background_independent_action_for_M1_V43_V44_V46_V47"] == "OPEN",
            "V56 unified action must remain OPEN")
    require(res["section_1_exponential_metric_and_conformal_frame"]["conformal_frame_kinetic_criterion"]["brans_dicke_PX0_ghost_free"] is True,
            "V56 Brans-Dicke conformal check drift")
    require(len(ce["counterexamples"]) == 7, "V56 expected 7 counterexamples")
    page = (root / "v56.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "V56 human authorship missing")
    require("PARTIALLY_OBSTRUCTED / OPEN" in page, "V56 open status badge missing")
    require("nec_violation_does_not_imply_ghost" in page, "V56 NEC vs ghost separation missing")
    return {"counterexamples": len(ce["counterexamples"])}


if __name__ == "__main__":
    s = verify_v56(ROOT)
    print(f"V56_GATE_OK counterexamples={s['counterexamples']}")
