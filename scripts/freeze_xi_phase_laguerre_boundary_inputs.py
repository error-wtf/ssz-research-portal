#!/usr/bin/env python3
"""Freeze laguerre_boundary reproduction inputs after successful preliminary-03.

Reads the successful preliminary report, writes the versioned kernel pin,
sets status OFFICIAL_FROZEN_AFTER_PRELIMINARY, binds the exact elaborated
type and the pin sha, and records the preliminary evidence block.
Fail-closed: refuses unless preliminary-03 is green.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722"
INPUTS = EVIDENCE / "reproduction-inputs.json"
PRELIM = EVIDENCE / "preliminary-target-validation-03"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    report_path = PRELIM / "reproduction.json"
    report = json.loads(report_path.read_text(encoding="utf-8"))
    assert report["ok"] is True, "preliminary-03 not green"
    assert report["recordEqualsPin"] is False, "unexpected pin equality before freeze"
    assert report["noSorryAx"] is True, "sorryAx present"
    record = report["targetRecord"]
    assert record["name"] == "RHPhaseParity.laguerre_boundary"

    target_jsonl = (PRELIM / "target.jsonl").read_text(encoding="utf-8")
    assert target_jsonl.startswith("KERNEL_EXPORT_BEGIN\n") and "KERNEL_EXPORT_END" in target_jsonl
    PIN.write_text(target_jsonl, encoding="utf-8")
    pin_sha = sha(PIN)
    record_sha = hashlib.sha256(
        json.dumps(record, ensure_ascii=False, sort_keys=True).encode("utf-8")
    ).hexdigest()

    inputs = json.loads(INPUTS.read_text(encoding="utf-8"))
    assert inputs["status"] == "PRELIMINARY_BEFORE_FREEZE", inputs["status"]
    inputs["status"] = "OFFICIAL_FROZEN_AFTER_PRELIMINARY"
    inputs["acceptance"]["elaboratedTypeExact"] = record["elaboratedType"]
    inputs["versionedKernelPin"] = {
        "path": "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl",
        "sha256": pin_sha,
    }
    inputs["preliminaryEvidence"] = {
        "role": "PRELIMINARY_NOT_OFFICIAL",
        "successful": "preliminary-target-validation-03/reproduction.json",
        "successfulSha256": sha(report_path),
        "targetRecordSha256": record_sha,
        "supersededIterations": [
            "preliminary-target-validation-01-failed-requiredeps",
            "preliminary-target-validation-02-superseded",
        ],
    }
    inputs["freezeNote"] = (
        "Exact elaborated type, dependency counts (76 type / 219 proof), the 16-entry required "
        "proofDep list, forbidden dependencies and the versioned kernel pin frozen after "
        "preliminary-target-validation-03 (green) and before official run1/run2. Iteration 01 "
        "failed closed on over-specified bare ofReal lemma names; iteration 02 was superseded "
        "after Complex.ofReal_zero/Complex.ofReal_im were added to the required list; both are "
        "preserved and hash-bound, neither is official evidence."
    )
    INPUTS.write_text(json.dumps(inputs, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("FROZEN")
    print("INPUTS_SHA256", sha(INPUTS))
    print("PIN_SHA256", pin_sha)
    print("RECORD_SHA256", record_sha)
    print("PRELIM_REPORT_SHA256", sha(report_path))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
