#!/usr/bin/env python3
"""Deterministic 60-dps references for the individual A_ramp laboratory.

Fixed X values and jump-point one-sided probes are defined before any browser
validation. These are numerical illustrations only: no fitting, no PNT/Mertens
proof, no RH claim, and no empirical prediction. The page builder consumes
this versioned file.

Definitions (matching forschung/riemann/prim-inversion/ChebyshevRamp.lean):
  psi_nat(x) = sum_{1 <= n <= floor(x)} Lambda(n)
  A_ramp(X)  = sum_{1 <= n <= floor(X)} Lambda(n) * (1/n - 1/X)
  R_cheb(c0, X) = A_ramp(X) - log(X) - c0,  with c0 = -(1 + euler_gamma)
Cross-check (theorem A_ramp_eq_integral_psi for X >= 1):
  integral_1^X psi_nat(t)/t^2 dt = sum_{k=1}^{floor(X)} psi_nat(k) * (1/k - 1/min(k+1, X))
Cross-check (theorem hasDerivAt_A_ramp_of_not_nat for X > 1, X not in N):
  A_ramp'(X) = psi_nat(X) / X^2
  R_cheb'(c0, X) = (psi_nat(X) - X) / X^2
Note: c0 = -(1 + euler_gamma) is cited from the source docstring only; no
asymptotic limit for R_cheb is formalized in ChebyshevRamp.lean.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from mpmath import euler, log, mp, mpf

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/numerical-references.json"
mp.dps = 60

X_VALUES = (
    "0.5", "1", "1.5", "2", "2.5", "3", "4", "5", "7", "8",
    "9", "10", "15.5", "20", "30", "50", "100", "200", "500",
)
JUMP_POINTS = (2, 3, 4, 5, 8, 9)
PROBE_DELTA = mpf("0.0001")


def prime_power_base(n: int) -> int | None:
    """Return prime p if n = p^k for some k >= 1, else None."""
    if n < 2:
        return None
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            return d if n == 1 else None
        d += 1
    return n


def von_mangoldt(n: int) -> mpf:
    p = prime_power_base(n)
    return log(mpf(p)) if p is not None else mpf(0)


def psi_nat(x: mpf) -> mpf:
    fl = int(mp.floor(x)) if x >= 1 else 0
    return sum((von_mangoldt(n) for n in range(1, fl + 1)), mpf(0))


def a_ramp(x: mpf) -> mpf:
    fl = int(mp.floor(x)) if x >= 1 else 0
    return sum((von_mangoldt(n) * (mpf(1) / n - mpf(1) / x) for n in range(1, fl + 1)), mpf(0))


def piecewise_integral_psi(x: mpf) -> mpf:
    if x < 1:
        return mpf(0)
    fl = int(mp.floor(x))
    total = mpf(0)
    running_psi = mpf(0)
    for k in range(1, fl + 1):
        running_psi += von_mangoldt(k)
        upper = min(mpf(k + 1), x)
        if upper > mpf(k):
            total += running_psi * (mpf(1) / mpf(k) - mpf(1) / upper)
    return total


def display(value: mpf) -> str:
    return mp.nstr(value, 18).replace("-", "−")


def main() -> None:
    c0 = -(mpf(1) + euler)
    rows = []
    max_integral_residual = mpf(0)
    for x_label in X_VALUES:
        x = mpf(x_label)
        is_int = (x == int(x))
        fl = int(mp.floor(x)) if x >= 1 else 0
        psi_val = psi_nat(x)
        a_val = a_ramp(x)
        int_val = piecewise_integral_psi(x) if x >= 1 else None
        int_res = abs(a_val - int_val) if int_val is not None else None
        if int_res is not None and int_res > max_integral_residual:
            max_integral_residual = int_res
        deriv_a = (psi_val / (x ** 2)) if (x > 1 and not is_int) else None
        r_val = (a_val - log(x) - c0) if x > 0 else None
        deriv_r = ((psi_val - x) / (x ** 2)) if (x > 1 and not is_int) else None
        sum_lam_over_n = sum((von_mangoldt(n) / n for n in range(1, fl + 1)), mpf(0))
        rows.append({
            "X": x_label,
            "floorX": int(math.floor(float(x_label))),
            "isInteger": bool(is_int),
            "psiNat": mp.nstr(psi_val, 30),
            "aRamp": mp.nstr(a_val, 30),
            "integralPsi": mp.nstr(int_val, 30) if int_val is not None else None,
            "integralResidual": mp.nstr(a_val - int_val, 30) if int_val is not None else None,
            "derivA": mp.nstr(deriv_a, 30) if deriv_a is not None else None,
            "rCheb": mp.nstr(r_val, 30) if r_val is not None else None,
            "derivR": mp.nstr(deriv_r, 30) if deriv_r is not None else None,
            "harmonicWeightedTerm": mp.nstr(sum_lam_over_n, 30),
            "psiOverX": mp.nstr(psi_val / x, 30) if x > 0 else None,
            "displayPsi": display(psi_val),
            "displayA": display(a_val),
            "displayDerivA": display(deriv_a) if deriv_a is not None else "— (Sprungstelle/Rand)",
            "displayR": display(r_val) if r_val is not None else "—",
        })

    jump_probes = []
    for n in JUMP_POINTS:
        xn = mpf(n)
        left_x = xn - PROBE_DELTA
        right_x = xn + PROBE_DELTA
        val_at = a_ramp(xn)
        val_left = a_ramp(left_x)
        val_right = a_ramp(right_x)
        lam_n = von_mangoldt(n)
        slope_left = psi_nat(left_x) / (xn ** 2)
        slope_right = psi_nat(right_x) / (xn ** 2)
        slope_jump = lam_n / (xn ** 2)
        jump_probes.append({
            "n": n,
            "primeBase": prime_power_base(n),
            "delta": mp.nstr(PROBE_DELTA, 10),
            "vonMangoldt": mp.nstr(lam_n, 30),
            "aAtN": mp.nstr(val_at, 30),
            "aLeft": mp.nstr(val_left, 30),
            "aRight": mp.nstr(val_right, 30),
            "leftSlopeLimit": mp.nstr(slope_left, 30),
            "rightSlopeLimit": mp.nstr(slope_right, 30),
            "slopeJump": mp.nstr(slope_jump, 30),
            "slopeJumpResidual": mp.nstr((slope_right - slope_left) - slope_jump, 30),
            "continuityMaxDiff": mp.nstr(max(abs(val_at - val_left), abs(val_right - val_at)), 30),
        })

    special_exact = {
        "aAt3ExactFormula": "log(2) / 6",
        "aAt3Exact": mp.nstr(log(mpf(2)) / 6, 30),
        "aAt3FromDef": mp.nstr(a_ramp(mpf(3)), 30),
        "aAt3Residual": mp.nstr(a_ramp(mpf(3)) - log(mpf(2)) / 6, 30),
        "aAt2Exact": "0",
        "aAt2FromDef": mp.nstr(a_ramp(mpf(2)), 30),
        "aAt1Exact": "0",
        "aAt1FromDef": mp.nstr(a_ramp(mpf(1)), 30),
    }

    payload = {
        "schemaVersion": 1,
        "unit": "a_ramp-6b7a7389f5",
        "declaration": "RH.ChebyshevRamp.A_ramp",
        "role": "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
        "mpmathDps": mp.dps,
        "generator": "scripts/reference_chebyshev_ramp_a_ramp.py",
        "generatorSha256": hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest(),
        "eulerGamma": mp.nstr(euler, 30),
        "c0": mp.nstr(c0, 30),
        "c0Note": "c0 = -(1 + euler_gamma) is cited from the ChebyshevRamp.lean docstring only; no asymptotic limit for R_cheb is formalized in Lean.",
        "fixedInputs": {
            "fitting": False,
            "xValues": list(X_VALUES),
            "jumpPoints": list(JUMP_POINTS),
            "probeDelta": mp.nstr(PROBE_DELTA, 10),
        },
        "maxIntegralResidual": mp.nstr(max_integral_residual, 30),
        "specialExact": special_exact,
        "rows": rows,
        "jumpProbes": jump_probes,
        "boundaries": [
            "Numerical values are 60-dps illustrations only, never a proof of PNT, Mertens' estimate, or RH.",
            "The piecewise integral check illustrates A_ramp_eq_integral_psi for X >= 1; the Lean proof establishes it for all real X >= 1.",
            "Derivatives are listed only for non-integer X > 1, matching the hypothesis of hasDerivAt_A_ramp_of_not_nat.",
        ],
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("REFERENCE_OK", OUT.relative_to(ROOT))
    print("SHA256", hashlib.sha256(OUT.read_bytes()).hexdigest())
    print("ROWS", len(rows), "JUMP_PROBES", len(jump_probes))
    print("MAX_INTEGRAL_RESIDUAL", mp.nstr(max_integral_residual, 12))
    print("A3_RESIDUAL", mp.nstr(a_ramp(mpf(3)) - log(mpf(2)) / 6, 12))
    print("R(500)", rows[-1]["displayR"], "R(100)", next(r["displayR"] for r in rows if r["X"] == "100"))


if __name__ == "__main__":
    main()
