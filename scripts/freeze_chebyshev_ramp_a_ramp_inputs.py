#!/usr/bin/env python3
"""Freeze a_ramp-6b7a7389f5 reproduction inputs after green preliminary-02.

Reads the successful preliminary-target-validation-02 report, writes the
versioned kernel pin data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl,
sets status OFFICIAL_FROZEN_AFTER_PRELIMINARY, binds the exact elaborated type,
record count, dependency counts, axiom set, script hash, and source-grounded
required proofDep list, and records both preliminary-01 (preserved failed axiom
probe on private numeric names) and preliminary-02 (green). Fail-closed.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
INPUTS = EV / "reproduction-inputs.json"
SCRIPT = ROOT / "scripts/reproduce_chebyshev_ramp_a_ramp_unit.py"
PRELIM_01_PROBE = EV / "preliminary-target-validation-01/axiom-probe.log"
PRELIM_02 = EV / "preliminary-target-validation-02/reproduction.json"
PRELIM_02_TARGET = EV / "preliminary-target-validation-02/target.jsonl"
PIN = ROOT / "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    assert PRELIM_02.is_file(), "preliminary-target-validation-02/reproduction.json missing"
    assert PRELIM_02_TARGET.is_file(), "preliminary-target-validation-02/target.jsonl missing"
    assert PRELIM_01_PROBE.is_file(), "preserved preliminary-01 axiom-probe.log missing"
    report = json.loads(PRELIM_02.read_text(encoding="utf-8"))
    assert report["ok"] is True and report["noSorryAx"] is True
    assert report["unit"] == "a_ramp-6b7a7389f5"
    assert report["declaration"] == "RH.ChebyshevRamp.A_ramp"
    assert report["axiomProbe"]["coveredCount"] == report["axiomProbe"]["declarationCount"] == report["recordCount"]
    assert report["axiomProbe"]["targetFirst"] is True

    record = report["targetRecord"]
    assert record["name"] == "RH.ChebyshevRamp.A_ramp" and record["kind"] == "def"
    assert not record["isPrivate"] and not record["isInternal"]
    assert record["axioms"] == ["Classical.choice", "Quot.sound", "propext"]

    pin_text = PRELIM_02_TARGET.read_text(encoding="utf-8")
    PIN.parent.mkdir(parents=True, exist_ok=True)
    PIN.write_text(pin_text, encoding="utf-8")

    inputs = json.loads(INPUTS.read_text(encoding="utf-8"))
    inputs["status"] = "OFFICIAL_FROZEN_AFTER_PRELIMINARY"
    inputs["scriptSha256"] = sha(SCRIPT)
    inputs["probe"]["expectedKernelRecordCount"] = report["recordCount"]
    inputs["acceptance"]["elaboratedTypeExact"] = record["elaboratedType"]
    inputs["acceptance"]["expectedTargetAxioms"] = record["axioms"]
    inputs["acceptance"]["expectedTypeDepCount"] = len(record["typeDeps"])
    inputs["acceptance"]["expectedProofDepCount"] = len(record["proofDeps"])
    inputs["acceptance"]["requireProofDeps"] = [
        "Finset.sum",
        "Finset.Icc",
        "Nat.floor",
        "ArithmeticFunction.vonMangoldt",
        "HMul.hMul",
        "HSub.hSub",
        "HDiv.hDiv",
    ]
    inputs["preliminaryEvidence"] = {
        "role": "PRELIMINARY_NOT_OFFICIAL",
        "successful": "preliminary-target-validation-02/reproduction.json",
        "successfulSha256": sha(PRELIM_02),
        "targetRecordSha256": sha(PRELIM_02_TARGET),
        "supersededIterations": [
            {
                "dir": "preliminary-target-validation-01",
                "reason": "Compile and kernel export passed, but #print axioms failed on Lean syntax for two _private.ChebyshevRamp.0.* numeric name components. Fixed in script using Lean.collectAxioms for private names while keeping #print axioms target-first for all 15 public/non-private constants.",
                "axiomProbeLogSha256": sha(PRELIM_01_PROBE),
            }
        ],
    }
    inputs["freezeNote"] = (
        f"Exact elaborated type, record count ({report['recordCount']}), dependency counts "
        f"({len(record['typeDeps'])} type / {len(record['proofDeps'])} proof), axiom set, "
        "and versioned kernel pin frozen after preserved preliminary-02 (green) and before "
        "official run1/run2. Every required proofDep is directly visible in ChebyshevRamp.lean:28-30. "
        "Preliminary-01 is preserved untouched as an honest failed axiom-probe syntax attempt. "
        "Anti-circularity forbid lists and the axiom whitelist were fixed before any run and are unchanged."
    )
    INPUTS.write_text(json.dumps(inputs, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("FREEZE_OK", inputs["unit"])
    print("INPUTS_SHA256", sha(INPUTS))
    print("PIN_SHA256", sha(PIN))
    print("RECORD_COUNT", report["recordCount"])
    print("TYPE_DEPS", len(record["typeDeps"]), "PROOF_DEPS", len(record["proofDeps"]))
    print("SCRIPT_SHA256", inputs["scriptSha256"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
