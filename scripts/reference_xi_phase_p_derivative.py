#!/usr/bin/env python3
"""Deterministic 60-dps references for the individual P_derivative laboratory.

Five (x,t) pairs and h=1e-3 are fixed before browser validation. These are
numerical illustrations only: no fitting, zero verification, RH/sign-gate
claim or empirical prediction. The page builder consumes this versioned file.
"""
import hashlib
import json
from pathlib import Path
from mpmath import diff, gamma, mp, mpc, mpf, pi, zeta

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/numerical-references.json"
mp.dps = 60
PAIRS = (("0", "0"), ("0.25", "0"), ("-0.25", "0"),
         ("0", "14.134725141734695"), ("0.2", "-5"))
H = mpf("1e-3")


def xi(s):
    return s * (s - 1) / 2 * pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def z(x, t):
    return mpf(1) / 2 + mpf(x) + mpc(0, 1) * mpf(t)


def values(x, t):
    point = z(x, t)
    X = xi(point)
    Xp = diff(lambda u: xi(point + u), mpf(0))
    Xpp = diff(lambda u: xi(point + u), mpf(0), 2)
    P = (Xp * X.conjugate()).real
    product = (Xpp * X.conjugate()).real
    norm = abs(Xp) ** 2
    return X, Xp, Xpp, P, product, norm, product + norm


def central(x, t):
    minus = values(mpf(x) - H, t)[3]
    plus = values(mpf(x) + H, t)[3]
    return (plus - minus) / (2 * H)


def display(value):
    text = mp.nstr(value, 19)
    return text.replace("-", "−")


def main():
    rows = []
    for x_label, t_label in PAIRS:
        X, Xp, Xpp, P, product, norm, derivative = values(x_label, t_label)
        difference = central(x_label, t_label)
        rows.append({
            "x": x_label, "t": t_label,
            "X": mp.nstr(X, 30), "Xp": mp.nstr(Xp, 30), "Xpp": mp.nstr(Xpp, 30),
            "P": mp.nstr(P, 30), "productTerm": mp.nstr(product, 30),
            "normTerm": mp.nstr(norm, 30), "derivative": mp.nstr(derivative, 30),
            "centralDifference": mp.nstr(difference, 30),
            "residual": mp.nstr(difference - derivative, 30),
            "displayP": display(P), "displayDerivative": display(derivative),
            "displayCentral": display(difference), "displayProduct": display(product),
            "displayNorm": display(norm),
        })
    payload = {
        "schemaVersion": 1,
        "unit": "p_derivative-031384e8ce",
        "declaration": "RHPhaseParity.P_derivative",
        "role": "NUMERICAL_ILLUSTRATION_NOT_PROOF_NOT_FITTING",
        "generator": "scripts/reference_xi_phase_p_derivative.py",
        "generatorSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixedInputs": {"pairs": [list(pair) for pair in PAIRS], "centralH": str(H),
                        "selection": "FIXED_BEFORE_BROWSER_VALIDATION", "fitting": False},
        "mpmathDps": mp.dps,
        "mpmathVersion": __import__("mpmath").__version__,
        "xiConvention": "xi(s)=s(s-1)/2*pi^(-s/2)*gamma(s/2)*zeta(s); z=1/2+x+i*t",
        "derivativeConvention": "P=Re(X'*conj(X)); D=Re(X''*conj(X))+|X'|^2; central=(P(x+h)-P(x-h))/(2h)",
        "rows": rows,
        "boundaries": [
            "Display values are rounded from 60-dps coordinator mpmath calculations, not exact special-value theorems.",
            "Independent browser QA recomputes derivatives at 50 dps and compares with absolute/relative tolerances.",
            "The external zero ordinate is only a fixed numerical input; no zero verification or RH claim is made.",
            "Central differences have truncation error and amplified roundoff for small h; numerical agreement is not a formal proof.",
            "At an exact zero X=0 the formal formula reduces to |X'|^2; the numerical external ordinate is not asserted to be an exact zero.",
        ],
    }
    OUT.write_text(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("NUMERICAL_REFERENCES_OK", OUT)
    print("SHA256", hashlib.sha256(OUT.read_bytes()).hexdigest())
    for row in rows:
        print(row["x"], row["t"], row["displayP"], row["displayDerivative"], row["displayCentral"], row["residual"])


if __name__ == "__main__":
    main()
