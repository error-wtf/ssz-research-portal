#!/usr/bin/env python3
"""Independent exact-rational and numerical verification for Casu-Casu B19.

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Verification scripting assistance only.
Zero fits; pure Python stdlib (fractions.Fraction + math + cmath).
"""
import cmath
import json
import math
from fractions import Fraction
from pathlib import Path

A, B, C = Fraction(6, 5), Fraction(3, 2), Fraction(15, 8)
GAMMA = 0.5772156649015328606

def fac(n):
    res, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res

def mu(n):
    f = fac(n)
    return 0 if any(e >= 2 for e in f.values()) else (-1 if len(f) % 2 else 1)

def tau(n):
    p = 1
    for e in fac(n).values():
        p *= (e + 1)
    return p

def W(y):
    return Fraction(1) if A <= y < B else (Fraction(-1) if B <= y < C else Fraction(0))

def K_W(z):
    s, m = Fraction(0), 1
    while m * z < C:
        s += W(m * z) / m
        m += 1
    return s

def elemT(X):
    s = Fraction(0)
    for n in range(1, int(C * X) + 2):
        w = W(Fraction(n) / X)
        if w != 0:
            s += Fraction(mu(n), n) * w
    return s

def vaughan_coeff(H, n):
    s = 0
    for d in range(1, min(H, n) + 1):
        if n % d == 0:
            e = n // d
            if e <= H:
                s += mu(d) * mu(e)
    return s

def harm_strict(v):
    s = Fraction(0)
    m = 1
    while m < v:
        s += Fraction(1, m)
        m += 1
    return s

def psi_left(v):
    return v - math.ceil(v) + 0.5

def b19_sawtooth(v):
    return (psi_left(float(A) * v) / float(A)
            - 2 * psi_left(float(B) * v) / float(B)
            + psi_left(float(C) * v) / float(C))

def main():
    # 1. B19.1 & B19.2 exact dyadic Vaughan identities (12 exact checks!)
    vaughan_checks = []
    for Y in [4, 10, 25]:
        H = int(math.floor(math.sqrt(2 * float(C) * Y)))
        for X in [Fraction(Y), Fraction(4 * Y, 3), Fraction(5 * Y, 3), Fraction(2 * Y)]:
            lhs = -elemT(X)
            rhs = Fraction(0)
            for n in range(1, H * H + 1):
                c = vaughan_coeff(H, n)
                if c != 0:
                    assert abs(c) <= tau(n)
                    rhs += Fraction(c, n) * K_W(Fraction(n) / X)
            assert lhs == rhs, f"B19.2 mismatch Y={Y}, X={X}: {lhs} vs {rhs}"
            vaughan_checks.append({"Y": Y, "H": H, "X": str(X), "neg_elemT": str(lhs), "exact_match": True})

    # 2. B19.3 strict harmonic Euler-Maclaurin & B19.4 K_W vs z * S(1/z)
    em_checks = []
    for v in [2.0, 3.0, 3.01, 10.0, 10.5, 50.25]:
        fv = Fraction(v).limit_denominator(1000)
        hs = float(harm_strict(fv))
        approx = math.log(float(fv)) + GAMMA - psi_left(float(fv)) / float(fv)
        err = abs(hs - approx)
        assert err * (float(fv) ** 2) < 1.0, f"EM err too large at v={v}: {err}"
        em_checks.append({"v": float(fv), "abs_err": round(err, 8), "err_v2": round(err * float(fv) ** 2, 6)})

    kw_checks = []
    for z in [Fraction(1, 5), Fraction(1, 10), Fraction(1, 25), Fraction(1, 50)]:
        exact_kw = float(K_W(z))
        # Exact K_W(z) = 2 H_<(B/z) - H_<(A/z) - H_<(C/z)
        assert K_W(z) == 2 * harm_strict(B / z) - harm_strict(A / z) - harm_strict(C / z)
        approx_kw = float(z) * b19_sawtooth(1.0 / float(z))
        err = abs(exact_kw - approx_kw)
        assert err / (float(z) ** 2) < 1.5
        kw_checks.append({"z": str(z), "K_W": round(exact_kw, 8), "zS": round(approx_kw, 8), "err_over_z2": round(err / (float(z) ** 2), 6)})

    # 3. B19.9 & B19.10 exact rational frequency compression (3 complete checks!)
    comp_checks = []
    for H, Z, L in [(4, 8, 5), (6, 12, 6), (8, 15, 7)]:
        X_test = 17.3
        # Direct sum
        direct = 0j
        for n in range(1, Z + 1):
            cn = vaughan_coeff(H, n)
            if cn == 0:
                continue
            for h in range(-L, L + 1):
                if h == 0:
                    continue
                direct += -(cn / (2 * math.pi * 1j * h)) * cmath.exp(2j * math.pi * (h / n) * X_test)
        # Compressed sum over reduced a/b
        comp = 0j
        seen = set()
        for b in range(1, Z + 1):
            for a in range(-L, L + 1):
                if a == 0 or math.gcd(abs(a), b) != 1:
                    continue
                kmax = min(Z // b, L // abs(a))
                coeff = -(1 / (2 * math.pi * 1j * a)) * sum(vaughan_coeff(H, b * k) / k for k in range(1, kmax + 1))
                comp += coeff * cmath.exp(2j * math.pi * (a / b) * X_test)
                seen.add((a, b))
        err = abs(direct - comp)
        assert err < 1e-12, f"Compression mismatch: {err}"
        comp_checks.append({"H": H, "Z": Z, "L": L, "reduced_freqs": len(seen), "abs_err": err})

    # 4. B19.11 & B19.12 coefficient L2 check + tau(n)^2 <= tau_4(n)
    def tau4(n):
        p = 1
        for e in fac(n).values():
            p *= (e + 1) * (e + 2) * (e + 3) // 6
        return p

    for n in range(1, 201):
        assert tau(n) ** 2 <= tau4(n)
    Z_t = 30
    H_t = 12
    L_t = 20
    sq_sum = 0.0
    for b in range(1, Z_t + 1):
        for a in range(-L_t, L_t + 1):
            if a == 0 or math.gcd(abs(a), b) != 1:
                continue
            kmax = min(Z_t // b, L_t // abs(a))
            coeff = -(1 / (2 * math.pi * 1j * a)) * sum(vaughan_coeff(H_t, b * k) / k for k in range(1, kmax + 1))
            sq_sum += abs(coeff) ** 2
    b19_12_bd = (Z_t / 12.0) * ((1 + math.log(Z_t)) ** 7)
    assert sq_sum <= b19_12_bd

    # 5. B19.14 common channel weights check: A=48/40, B=60/40, C=75/40
    assert A == Fraction(48, 40) and B == Fraction(60, 40) and C == Fraction(75, 40)
    assert Fraction(1) / A == Fraction(5, 6)
    assert Fraction(-2) / B == Fraction(-4, 3)
    assert Fraction(1) / C == Fraction(8, 15)

    out = {
        "schema_version": "1.0.0",
        "human_authors": ["Lino Casu", "Carmen Casu"],
        "license": "LicenseRef-ACSL-1.4",
        "ai_role": "Verification scripting assistance only",
        "status": "ALL_B19_EXACT_RATIONAL_CHECKS_PASS",
        "vaughan_dyadic_checks_count": len(vaughan_checks),
        "vaughan_dyadic_checks": vaughan_checks,
        "euler_maclaurin_harm_strict": em_checks,
        "kw_sawtooth_checks": kw_checks,
        "rational_compression_checks": comp_checks,
        "b19_12_check": {"Z": Z_t, "L": L_t, "sum_abs_a_sq": round(sq_sum, 6), "bound": round(b19_12_bd, 2)},
        "tau_sq_le_tau4_1_200": True,
        "channel_weights_exact": {"w48": "5/6", "w60": "-4/3", "w75": "8/15"},
    }
    Path("B19_NUMERICAL_CHECKS.json").write_text(json.dumps(out, indent=2) + "\n")
    print("ALL_B19_EXACT_RATIONAL_CHECKS_PASS")
    print(f"  {len(vaughan_checks)} exact dyadic Vaughan checks, {len(comp_checks)} compression checks (err < 1e-12)")
    print(f"  B19.12: sum|a|^2={sq_sum:.4f} <= {b19_12_bd:.2f}")

if __name__ == "__main__":
    main()
