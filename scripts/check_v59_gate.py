#!/usr/bin/env python3
"""Automated integrity gate for SSZ V59 (v59.html + V59_* + Zenodo 6515984 erratum)."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_v59(root: Path = ROOT) -> dict:
    vdir = root / "data" / "v56-v60"
    blind = json.loads((vdir / "V59_BLIND_PREDICTION_COMMITMENTS.json").read_text(encoding="utf-8"))
    require(blind["merkle_root_sha256"] == "3b451e949ccaedec8d9501297663161e7d777d06fb830ee6dad984a105f68061",
            "V59 blind prediction Merkle root drift")
    require(len(blind["commitments"]) == 4, "V59 expected 4 blind commitments")
    page = (root / "v59.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "V59 human authorship missing")
    require("6515984" in page and "maize" in page.lower(), "V59 Zenodo 6515984 maize erratum must stay visible")
    require("3b451e949ccaedec8d9501297663161e7d777d06fb830ee6dad984a105f68061" in page, "V59 Merkle root missing in HTML")
    return {"blind_commitments": len(blind["commitments"])}


if __name__ == "__main__":
    s = verify_v59(ROOT)
    print(f"V59_GATE_OK blind_commitments={s['blind_commitments']}")
