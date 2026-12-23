#!/usr/bin/env python3
"""Deterministic 60-dps references for the individual laguerre_boundary laboratory.

Five t values and h=1e-3 are fixed before browser validation. These are
numerical illustrations only: no fitting, zero verification, RH/sign-gate
claim or empirical prediction. The page builder consumes this versioned file.

Conventions (fixed here, before any browser expectation exists):
  X(z)   = xi(1/2 + z),  xi(s) = s(s-1)/2 * pi^(-s/2) * gamma(s/2) * zeta(s)
  A(t)   = Re X(i t)
  A'(t)  = -Im X'(i t)      (formal: A_derivative)
  A''(t) = -Re X''(i t)     (formal: A_second)
  target T(t) = A'(t)^2 - A(t)*A''(t)   (the laguerre_boundary slope at x=0)
  central quotient C(h,t) = (P(h,t) - P(-h,t)) / (2h),  P(x,t)=Re(X'(x+it)*conj(X(x+it)))
X' and X'' at i*t are computed by mpmath.diff along the real direction
(holomorphic derivative, direction-independent).
"""
import hashlib
import json
from pathlib import Path
from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/numerical-references.json"
mp.dps = 60
T_VALUES = ("0", "1", "-2.5", "14.134725141734695", "30")
H = mpf("1e-3")


def xi(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def X(z):
    return xi(mpf(1) / 2 + z)


def axis_values(t):
    """A, A', A'' and the P_derivative-form cross-check at the axis point i*t."""
    point = mpc(0, 1) * mpf(t)
    Xv = X(point)
    Xp = diff(lambda u: X(point + u), mpf(0))
    Xpp = diff(lambda u: X(point + u), mpf(0), 2)
    A = Xv.real
    A1 = -Xp.imag
    A2 = -Xpp.real
    target = A1 ** 2 - A * A2
    # P_derivative form at x=0: Re(X''*conj(X)) + |X'|^2
    pform = (Xpp * Xv.conjugate()).real + abs(Xp) ** 2
    return Xv, Xp, Xpp, A, A1, A2, target, pform


def P(x, t):
    point = mpf(x) + mpc(0, 1) * mpf(t)
    Xv = X(point)
    Xp = diff(lambda u: X(point + u), mpf(0))
    return (Xp * Xv.conjugate()).real


def central(t):
    return (P(H, t) - P(-H, t)) / (2 * H)


def display(value):
    text = mp.nstr(value, 19)
    return text.replace("-", "−")


def main():
    rows = []
    for t_label in T_VALUES:
        t = mpf(t_label)
        Xv, Xp, Xpp, A, A1, A2, target, pform = axis_values(t_label)
        difference = central(t_label)
        rows.append({
            "t": t_label,
            "X": mp.nstr(Xv, 30), "Xp": mp.nstr(Xp, 30), "Xpp": mp.nstr(Xpp, 30),
            "A": mp.nstr(A, 30), "A1": mp.nstr(A1, 30), "A2": mp.nstr(A2, 30),
            "target": mp.nstr(target, 30), "pDerivativeForm": mp.nstr(pform, 30),
            "centralDifference": mp.nstr(difference, 30),
            "residual": mp.nstr(difference - target, 30),
            "pFormResidual": mp.nstr(pform - target, 30),
            "displayA": display(A), "displayA1": display(A1), "displayA2": display(A2),
            "displayTarget": display(target), "displayCentral": display(difference),
        })
    payload = {
        "schemaVersion": 1,
        "unit": "laguerre_boundary-476ac6558f",
        "declaration": "RHPhaseParity.laguerre_boundary",
        "role": "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
        "generator": "scripts/reference_xi_phase_laguerre_boundary.py",
        "generatorSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixedInputs": {"tValues": list(T_VALUES), "centralH": str(H),
                        "selection": "FIXED_BEFORE_BROWSER_VALIDATION", "fitting": False},
        "mpmathDps": mp.dps,
        "mpmathVersion": __import__("mpmath").__version__,
        "xiConvention": "xi(s)=s(s-1)/2*pi^(-s/2)*gamma(s/2)*zeta(s); X(z)=xi(1/2+z); axis point z=i*t",
        "derivativeConvention": ("A=Re X(it); A'=-Im X'(it); A''=-Re X''(it); "
                                 "target=A'^2-A*A''; central=(P(h,t)-P(-h,t))/(2h) with h=1e-3; "
                                 "P(x,t)=Re(X'(x+it)*conj(X(x+it)))"),
        "rows": rows,
        "boundaries": [
            "Display values are rounded from 60-dps coordinator mpmath calculations, not exact special-value theorems.",
            "Independent browser QA recomputes the same quantities at 50 dps and compares with absolute/relative tolerances.",
            "The external zero ordinate 14.134725141734695 is only a fixed numerical input; no zero verification or RH claim is made.",
            "Central differences have truncation error and amplified roundoff for small h; numerical agreement is not a formal proof.",
            "The P_derivative-form cross-check Re(X''*conj(X))+|X'|^2 at the axis is an independent algebraic route to the same target value; both routes share the same numerically approximated X', X''.",
        ],
    }
    OUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("NUMERICAL_REFERENCES_OK", OUT)
    print("SHA256", hashlib.sha256(OUT.read_bytes()).hexdigest())
    for row in rows:
        print(row["t"], row["displayA"], row["displayA1"], row["displayA2"],
              row["displayTarget"], row["displayCentral"], row["residual"], row["pFormResidual"])


if __name__ == "__main__":
    main()
