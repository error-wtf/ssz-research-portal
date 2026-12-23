#!/usr/bin/env python3
"""Deterministic 60-dps mpmath references for the A_second page table.

Fixed inputs are five published t values. Numerical illustrations only: no
fitting, no proof, no RH/sign-gate claim. The page builder consumes this
versioned output instead of hardcoded literals.
"""
import hashlib
import json
from pathlib import Path
from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta
from mpmath import re as mp_re

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/numerical-references.json"
mp.dps = 60
T_VALUES = ("0", "5", "-5", "14.134725141734695", "21.022039638771552")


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
    for label in T_VALUES:
        t_value = mpf(label)
        a = A(t_value)
        ap = diff(A, t_value)
        app = diff(A, t_value, 2)
        xp = diff(lambda u: xi(mpf(1) / 2 + u + mpc(0, 1) * t_value), mpf(0))
        xpp = diff(lambda u: xi(mpf(1) / 2 + u + mpc(0, 1) * t_value), mpf(0), 2)
        rows.append({
            "t": label, "A": mp.nstr(a, 30), "Ap": mp.nstr(ap, 30), "App": mp.nstr(app, 30),
            "Xp": mp.nstr(xp, 30), "Xpp": mp.nstr(xpp, 30),
            "minusReXpp": mp.nstr(-xpp.real, 30),
            "rotatedRe": mp.nstr((mpc(0, 1) * mpc(0, 1) * xpp).real, 30),
            "displayA": display_a(a), "displayAp": display_signed(ap), "displayApp": display_signed(app),
        })
    payload = {
        "schemaVersion": 1,
        "unit": "a_second-1c16dda788",
        "declaration": "RHPhaseParity.A_second",
        "role": "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
        "generator": "scripts/reference_xi_phase_a_second.py",
        "generatorSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixedInputs": {"tValues": list(T_VALUES), "selection": "FIXED_BEFORE_BROWSER_VALIDATION", "fitting": False},
        "mpmathDps": mp.dps,
        "mpmathVersion": __import__("mpmath").__version__,
        "xiConvention": "xi(s)=s(s-1)/2*pi^(-s/2)*gamma(s/2)*zeta(s); A(t)=Re xi(1/2+i*t)",
        "derivativeConvention": "Ap=diff(A,t); App=diff(A,t,2); Xpp=diff(u=>xi(1/2+u+i*t),0,2); target=-Re(Xpp)=Re(i^2*Xpp)",
        "rows": rows,
        "boundaries": [
            "Display values are rounded from 60-dps coordinator mpmath calculations; they are not exact special-value theorems.",
            "Independent browser QA separately recomputes references at 50 dps; near-zero values are compared with absolute tolerance.",
            "External zero ordinates are fixed numerical inputs only; no zero verification, RH proof, sign-gate closure or empirical prediction is claimed.",
            "Second central differences have O(h^2) truncation error and amplified roundoff for small h; numerical agreement is not a formal derivative proof.",
        ],
    }
    OUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("NUMERICAL_REFERENCES_OK", OUT)
    print("SHA256", hashlib.sha256(OUT.read_bytes()).hexdigest())
    for row in rows:
        print(row["t"], row["displayA"], row["displayAp"], row["displayApp"])


if __name__ == "__main__":
    main()
