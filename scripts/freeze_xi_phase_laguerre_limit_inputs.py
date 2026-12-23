#!/usr/bin/env python3
"""Freeze laguerre_limit reproduction inputs after green preliminary-01.

Reads the successful preliminary report, writes the versioned kernel pin,
sets status OFFICIAL_FROZEN_AFTER_PRELIMINARY, binds the exact elaborated
type, the dependency counts (44 type / 110 proof) and the source-grounded
8-entry required proofDep list, and records the preliminary evidence block.
Fail-closed: refuses unless preliminary-01 is green.

Transparency note (zero fitting): the required proofDep list and the counts
are bound here, AFTER the preserved green preliminary run and BEFORE any
official run, exactly following the laguerre_boundary precedent (their
freezeNote documents the same order). Every required entry is grounded in
the visible source proof text of XiPhase.lean:94-98 (simpa only [zero_add,
P_axis, sub_zero, smul_eq_mul, div_eq_inv_mul] using!
(laguerre_boundary t).tendsto_slope_zero) or in the theorem statement; the
anti-circularity forbid lists and the axiom whitelist were fixed BEFORE any
validation run and are unchanged. smul_eq_mul appears in the source simpa
list but is honestly absent from the elaborated proof term and is therefore
NOT required.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722"
INPUTS = EVIDENCE / "reproduction-inputs.json"
PRELIM = EVIDENCE / "preliminary-target-validation-01"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl"

REQUIRE_PROOF_DEPS = [
    "RHPhaseParity.laguerre_boundary",
    "RHPhaseParity.P_axis",
    "HasDerivAt.tendsto_slope_zero",
    "RHPhaseParity.P",
    "RHPhaseParity.A",
    "zero_add",
    "sub_zero",
    "div_eq_inv_mul",
]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    report_path = PRELIM / "reproduction.json"
    report = json.loads(report_path.read_text(encoding="utf-8"))
    assert report["ok"] is True, "preliminary-01 not green"
    assert report["recordEqualsPin"] is False, "unexpected pin equality before freeze"
    assert report["noSorryAx"] is True, "sorryAx present"
    record = report["targetRecord"]
    assert record["name"] == "RHPhaseParity.laguerre_limit"

    proof_deps = set(record["proofDeps"])
    for dep in REQUIRE_PROOF_DEPS:
        assert dep in proof_deps, f"required proofDep missing from preliminary record: {dep}"
    assert "smul_eq_mul" not in proof_deps, "smul_eq_mul unexpectedly present; re-review required list"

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
    inputs["acceptance"]["expectedTypeDepCount"] = len(record["typeDeps"])
    inputs["acceptance"]["expectedProofDepCount"] = len(record["proofDeps"])
    inputs["acceptance"]["requireProofDeps"] = REQUIRE_PROOF_DEPS
    inputs["versionedKernelPin"] = {
        "path": "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl",
        "sha256": pin_sha,
    }
    inputs["preliminaryEvidence"] = {
        "role": "PRELIMINARY_NOT_OFFICIAL",
        "successful": "preliminary-target-validation-01/reproduction.json",
        "successfulSha256": sha(report_path),
        "targetRecordSha256": record_sha,
        "supersededIterations": [],
    }
    inputs["freezeNote"] = (
        "Exact elaborated type, dependency counts (44 type / 110 proof), the source-grounded 8-entry "
        "required proofDep list, forbidden dependencies and the versioned kernel pin frozen after "
        "preliminary-target-validation-01 (green, first iteration, no superseded iterations) and before "
        "official run1/run2. The required list and counts were bound after the preserved preliminary run "
        "and before any official run, following the laguerre_boundary precedent; every required entry is "
        "grounded in the visible source proof text (XiPhase.lean:94-98) or the theorem statement. "
        "smul_eq_mul appears in the source simpa list but is honestly absent from the elaborated proof "
        "term and is therefore not required. The anti-circularity forbid lists and the axiom whitelist "
        "were fixed before any validation run and are unchanged. The preliminary run is preserved and "
        "hash-bound as PRELIMINARY_NOT_OFFICIAL; only official run1/run2 are official evidence."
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
