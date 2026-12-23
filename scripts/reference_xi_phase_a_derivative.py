#!/usr/bin/env python3
"""Deterministic 60-dps mpmath references for the A_derivative page table.

Numerical illustrations only: no fitting, no proof, no RH/sign-gate claim.
The page builder consumes this versioned output instead of hardcoded literals.
"""
import hashlib
import json
from pathlib import Path
from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta
from mpmath import re as mp_re

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/numerical-references.json"
mp.dps = 60


def xi(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def A(t):
    return mp_re(xi(mpf(1) / 2 + mpc(0, 1) * mpf(t)))


def superscript(number):
    return str(number).replace("-", "⁻").replace("0", "⁰").replace("1", "¹").replace("2", "²").replace("3", "³").replace("4", "⁴").replace("5", "⁵").replace("6", "⁶").replace("7", "⁷").replace("8", "⁸").replace("9", "⁹")


def display_a(value):
    if abs(value) < mpf("1e-10"):
        text = mp.nstr(value, 3)
        mantissa, exponent = text.split("e")
        return "≈" + mantissa.replace("-", "−") + "·10" + superscript(int(exponent))
    return mp.nstr(value, 19).replace("-", "−")


def display_signed(value):
    if value == 0:
        return "0"
    text = mp.nstr(value, 19)
    if text.startswith("-"):
        return "−" + text[1:]
    return "+" + text


def main():
    rows = []
    for label, t in (("0", "0"), ("5", "5"), ("-5", "-5"),
                     ("14.134725141734695", "14.134725141734695"),
                     ("21.022039638771552", "21.022039638771552")):
        t_value = mpf(t)
        a = A(t_value)
        ap = diff(A, t_value)
        xp = diff(lambda u: xi(mpf(1) / 2 + u + mpc(0, 1) * t_value), mpf(0))
        rows.append({
            "t": t, "A": mp.nstr(a, 30), "Ap": mp.nstr(ap, 30),
            "Xp": mp.nstr(xp, 30), "minusImXp": mp.nstr(-xp.imag, 30),
            "rotatedRe": mp.nstr((mpc(0, 1) * xp).real, 30),
            "displayA": display_a(a), "displayAp": display_signed(ap),
        })
    payload = {
        "schemaVersion": 1,
        "unit": "a_derivative-6a41c19cdd",
        "declaration": "RHPhaseParity.A_derivative",
        "role": "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
        "generator": "scripts/reference_xi_phase_a_derivative.py",
        "generatorSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "mpmathDps": mp.dps,
        "mpmathVersion": __import__("mpmath").__version__,
        "xiConvention": "xi(s)=s(s-1)/2*pi^(-s/2)*gamma(s/2)*zeta(s); A(t)=Re xi(1/2+i*t)",
        "rows": rows,
        "boundaries": [
            "Display values are rounded from 60-dps coordinator mpmath calculations; they are not exact special-value theorems.",
            "Independent browser QA separately recomputes references at 50 dps; near-zero A values are floating-point noise and are compared with absolute tolerance.",
            "External zero ordinates are numerical inputs only; no zero verification, RH proof, sign-gate closure or empirical prediction is claimed.",
        ],
    }
    OUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("NUMERICAL_REFERENCES_OK", OUT)
    print("SHA256", hashlib.sha256(OUT.read_bytes()).hexdigest())
    for row in rows:
        print(row["t"], row["displayA"], row["displayAp"])


if __name__ == "__main__":
    main()
