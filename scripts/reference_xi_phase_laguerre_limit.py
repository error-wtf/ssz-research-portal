#!/usr/bin/env python3
"""Deterministic 60-dps references for the individual laguerre_limit laboratory.

Five t values and ten two-sided u values are fixed before any browser
validation. These are numerical illustrations only: no fitting, zero
verification, RH/sign-gate claim or empirical prediction. The page builder
consumes this versioned file.

Conventions (fixed here, before any browser expectation exists; identical to
the published laguerre_boundary unit for cross-unit consistency):
  X(z)   = xi(1/2 + z),  xi(s) = s(s-1)/2 * pi^(-s/2) * gamma(s/2) * zeta(s)
  A(t)   = Re X(i t)
  A'(t)  = -Im X'(i t)      (formal: A_derivative)
  A''(t) = -Re X''(i t)     (formal: A_second)
  limit value T(t) = A'(t)^2 - A(t)*A''(t)   (the laguerre_limit limit value,
                       identically the laguerre_boundary derivative value)
  P(x,t) = Re(X'(x+it)*conj(X(x+it)))
  quotient Q(u,t) = P(u,t)/u   (the laguerre_limit slope function; because
                       P(0,t)=0 by P_axis this IS the difference quotient
                       (P(u,t)-P(0,t))/(u-0) at 0)
X' and X'' at i*t are computed by mpmath.diff along the real direction
(holomorphic derivative, direction-independent). Q(u,t) must converge to
T(t) two-sided as u -> 0 (punctured); the residual Q-T is O(u^2) up to
roundoff amplified by 1/|u| (P is odd in x by P_horizontal, so P(u,t)
contains only odd powers of u and the linear term cancels in Q-T).
"""
import hashlib
import json
from pathlib import Path
from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/numerical-references.json"
mp.dps = 60
T_VALUES = ("0", "1", "-2.5", "14.134725141734695", "30")
U_VALUES = ("1", "0.1", "0.01", "0.001", "0.0001",
            "-0.0001", "-0.001", "-0.01", "-0.1", "-1")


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
    # P_derivative form at x=0: Re(X''*conj(X)) + |X'|^2 (same algebraic
    # identity as the laguerre_boundary unit; the limit value equals the
    # boundary derivative value by target_limit_unique).
    pform = (Xpp * Xv.conjugate()).real + abs(Xp) ** 2
    return Xv, Xp, Xpp, A, A1, A2, target, pform


def P(x, t):
    point = mpf(x) + mpc(0, 1) * mpf(t)
    Xv = X(point)
    Xp = diff(lambda u: X(point + u), mpf(0))
    return (Xp * Xv.conjugate()).real


def display(value):
    text = mp.nstr(value, 19)
    return text.replace("-", "−")


def main():
    rows = []
    for t_label in T_VALUES:
        Xv, Xp, Xpp, A, A1, A2, target, pform = axis_values(t_label)
        p0 = P(mpf(0), t_label)  # numerical illustration of P_axis (P 0 t = 0)
        quotients = []
        for u_label in U_VALUES:
            u = mpf(u_label)
            pu = P(u, t_label)
            q = pu / u
            quotients.append({
                "u": u_label,
                "P": mp.nstr(pu, 30),
                "quotient": mp.nstr(q, 30),
                "residual": mp.nstr(q - target, 30),
                "displayQuotient": display(q),
                "displayResidual": display(q - target),
            })
        # honest numerical convergence observation (illustration, not proof):
        # every residual at |u|<=1e-3 must be smaller than both |u|=1 residuals
        def absres(label):
            return abs(mpf(next(q["residual"] for q in quotients if q["u"] == label)))
        small = max(absres(l) for l in ("0.001", "0.0001", "-0.0001", "-0.001"))
        large = max(absres("1"), absres("-1"))
        rows.append({
            "t": t_label,
            "X": mp.nstr(Xv, 30), "Xp": mp.nstr(Xp, 30), "Xpp": mp.nstr(Xpp, 30),
            "A": mp.nstr(A, 30), "A1": mp.nstr(A1, 30), "A2": mp.nstr(A2, 30),
            "target": mp.nstr(target, 30), "pDerivativeForm": mp.nstr(pform, 30),
            "pAxisValue": mp.nstr(p0, 30),
            "pFormResidual": mp.nstr(pform - target, 30),
            "quotients": quotients,
            "convergenceObserved": bool(small < large),
            "maxSmallAbsResidual": mp.nstr(small, 30),
            "maxLargeAbsResidual": mp.nstr(large, 30),
            "displayA": display(A), "displayA1": display(A1), "displayA2": display(A2),
            "displayTarget": display(target),
            "displayQuotientSmallest": display(mpf(quotients[4]["quotient"])),
        })
    payload = {
        "schemaVersion": 1,
        "unit": "laguerre_limit-c24fe88703",
        "declaration": "RHPhaseParity.laguerre_limit",
        "role": "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
        "generator": "scripts/reference_xi_phase_laguerre_limit.py",
        "generatorSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixedInputs": {"tValues": list(T_VALUES), "uValues": list(U_VALUES),
                        "selection": "FIXED_BEFORE_BROWSER_VALIDATION", "fitting": False},
        "mpmathDps": mp.dps,
        "mpmathVersion": __import__("mpmath").__version__,
        "xiConvention": "xi(s)=s(s-1)/2*pi^(-s/2)*gamma(s/2)*zeta(s); X(z)=xi(1/2+z); axis point z=i*t",
        "derivativeConvention": ("A=Re X(it); A'=-Im X'(it); A''=-Re X''(it); "
                                 "limit value T=A'^2-A*A''; P(x,t)=Re(X'(x+it)*conj(X(x+it))); "
                                 "quotient Q(u,t)=P(u,t)/u (two-sided, punctured at u=0); "
                                 "conventions identical to the published laguerre_boundary unit"),
        "rows": rows,
        "boundaries": [
            "Display values are rounded from 60-dps coordinator mpmath calculations, not exact special-value theorems.",
            "Independent browser QA recomputes the same quantities at 50 dps and compares with absolute/relative tolerances.",
            "The external zero ordinate 14.134725141734695 is only a fixed numerical input; no zero verification or RH claim is made.",
            "Q(u,t)=P(u,t)/u converges to T(t) two-sided as u->0 (punctured); the residual is O(u^2) (P odd in x: only odd powers appear, the linear term cancels in Q-T) plus roundoff amplified by 1/|u|, so very small |u| loses digits; numerical agreement is not a formal proof.",
            "pAxisValue P(0,t) is numerically ~0 and only illustrates the proven theorem P_axis (P 0 t = 0); it is not a verification of it.",
            "The P_derivative-form cross-check Re(X''*conj(X))+|X'|^2 at the axis is an independent algebraic route to the same limit value; both routes share the same numerically approximated X', X''.",
            "convergenceObserved is a fixed-input numerical observation on the frozen u grid, not a proof of the Tendsto statement; the formal proof is the Lean theorem laguerre_limit.",
        ],
    }
    OUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("NUMERICAL_REFERENCES_OK", OUT)
    print("SHA256", hashlib.sha256(OUT.read_bytes()).hexdigest())
    for row in rows:
        print(row["t"], "A=", row["displayA"], "A1=", row["displayA1"], "A2=", row["displayA2"],
              "T=", row["displayTarget"], "Q(1e-4)=", row["displayQuotientSmallest"],
              "pAxis=", mp.nstr(mpf(row["pAxisValue"]), 6), "conv=", row["convergenceObserved"],
              "pFormRes=", mp.nstr(mpf(row["pFormResidual"]), 6))


if __name__ == "__main__":
    main()
