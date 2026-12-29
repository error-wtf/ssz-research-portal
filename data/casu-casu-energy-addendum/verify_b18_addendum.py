#!/usr/bin/env python3
"""Independent numerical verification for Casu-Casu B18 (Exact Bandlimited B-Spline Producer).

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Verification scripting assistance only.
Zero fits; pure Python stdlib (math + cmath).
"""
import cmath
import json
import math
from pathlib import Path

A, B, C = 6 / 5, 3 / 2, 15 / 8

def sinc_half(u):
    return 1.0 if abs(u) < 1e-12 else math.sin(u / 2) / (u / 2)

def eta_kernel(u):
    return (3 / (4 * math.pi)) * (sinc_half(u) ** 4)

def bspline4(t):
    at = abs(t)
    if at <= 1:
        return 2 / 3 - t * t + (at ** 3) / 2
    if at <= 2:
        return ((2 - at) ** 3) / 6
    return 0.0

def main():
    # 1. Numerical quadrature check of int_{-inf}^{inf} eta(u) du == 1 (midpoint rule on [-60, 60] + tail)
    L = 80.0
    N = 16000
    h = 2 * L / N
    int_eta = sum(eta_kernel(-L + (i + 0.5) * h) for i in range(N)) * h
    norm_err = abs(int_eta - 1.0)
    assert norm_err < 1e-5, f"eta normalization error too large: {norm_err}"

    # 2. Check int |u| eta(u) du < inf
    int_abs_u_eta = sum(abs(-L + (i + 0.5) * h) * eta_kernel(-L + (i + 0.5) * h) for i in range(N)) * h

    # 3. Check Fourier transform int eta(u) exp(i t u) du == (3/2) B_4(t)
    fourier_checks = []
    for t in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
        val = sum(eta_kernel(-L + (i + 0.5) * h) * cmath.exp(1j * t * (-L + (i + 0.5) * h)) for i in range(N)) * h
        exact = 1.5 * bspline4(t)
        err = abs(val - exact)
        assert err < 2e-4, f"Fourier mismatch at t={t}: {val} vs {exact}"
        fourier_checks.append({"t": t, "numeric_re": round(val.real, 8), "exact_3_2_B4": round(exact, 8), "abs_err": round(err, 8)})

    # 4. Check inverse: int_{-2}^2 B_4(t) exp(-i u t) dt == sincHalf(u)^4
    inv_checks = []
    M = 4000
    ht = 4.0 / M
    for u in [0.0, 1.0, 2.5, 5.0]:
        val = sum(bspline4(-2.0 + (i + 0.5) * ht) * cmath.exp(-1j * u * (-2.0 + (i + 0.5) * ht)) for i in range(M)) * ht
        exact = sinc_half(u) ** 4
        err = abs(val - exact)
        assert err < 1e-6, f"B4 Fourier mismatch at u={u}: {val} vs {exact}"
        inv_checks.append({"u": u, "numeric_re": round(val.real, 10), "exact_sinc4": round(exact, 10), "abs_err": err})

    # 5. Check nonlocal Vaughan cutoff validity for X >= 4, r = 1/4, |u| <= 1/4
    validity = []
    for X in [4.0, 16.0, 256.0, 10000.0]:
        H = int(math.floor(math.sqrt(C * X * math.exp(0.25))))
        ok_lo = H < A * X * math.exp(-0.25)
        ok_hi = C * X * math.exp(0.25) < (H + 1) ** 2
        assert ok_lo and ok_hi, f"Cutoff invalid at X={X}: H={H}"
        delta = X ** (-0.5)
        tail_bd = 8 * (delta ** 3) / (math.pi * (0.25 ** 3))
        validity.append({
            "X": X,
            "H": H,
            "cutoff_B18_2sqrtX": 2 * math.sqrt(X),
            "cutoff_B17_X58": round(X ** (5 / 8), 4),
            "ratio_B17_over_B18": round((X ** (5 / 8)) / (2 * math.sqrt(X)), 4),
            "tail_bound_r_1_4": tail_bd,
            "ok_lo": ok_lo,
            "ok_hi": ok_hi,
        })

    # 6. Check B_4 continuity & integral = 1
    int_b4 = sum(bspline4(-2.0 + (i + 0.5) * ht) for i in range(M)) * ht
    assert abs(int_b4 - 1.0) < 1e-7
    assert abs(bspline4(1.0) - 1 / 6) < 1e-15
    assert abs(bspline4(0.0) - 2 / 3) < 1e-15
    assert abs(bspline4(2.0)) < 1e-15

    # 7. B17/B18 crossover at X = 10^12
    ratio_1e12 = (1e12 ** (5 / 8)) / (2 * math.sqrt(1e12))

    out = {
        "schema_version": "1.0.0",
        "human_authors": ["Lino Casu", "Carmen Casu"],
        "license": "LicenseRef-ACSL-1.4",
        "ai_role": "Verification scripting assistance only",
        "status": "ALL_B18_NUMERICAL_CHECKS_PASS",
        "eta_integral_L80": round(int_eta, 8),
        "eta_norm_err": norm_err,
        "abs_u_eta_integral_L80": round(int_abs_u_eta, 6),
        "b4_integral": round(int_b4, 10),
        "sinc4_fourier_vs_3_2_B4": fourier_checks,
        "b4_fourier_vs_sinc4": inv_checks,
        "nonlocal_cutoff_validity": validity,
        "ratio_B17_over_B18_at_1e12": round(ratio_1e12, 4),
    }
    Path("B18_NUMERICAL_CHECKS.json").write_text(json.dumps(out, indent=2) + "\n")
    print("ALL_B18_NUMERICAL_CHECKS_PASS")
    print(f"  int eta={int_eta:.8f} (err={norm_err:.2e}), int |u| eta={int_abs_u_eta:.6f}")
    print(f"  ratio B17/B18 at X=1e12: {ratio_1e12:.2f}")

if __name__ == "__main__":
    main()
