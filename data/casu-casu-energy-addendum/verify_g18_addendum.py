#!/usr/bin/env python3
"""Independent exact-rational and numerical verification for the 18-module Casu-Casu addendum.

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Verification scripting assistance only.
Zero fits; pure Python stdlib (fractions.Fraction + math).
"""
import json
import math
from fractions import Fraction
from pathlib import Path

A = Fraction(6, 5)
B = Fraction(3, 2)
C = Fraction(15, 8)

def factorize(n):
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res

def mu(n):
    fac = factorize(n)
    if any(e >= 2 for e in fac.values()):
        return 0
    return -1 if len(fac) % 2 == 1 else 1

def omega(n):
    return len(factorize(n))

def totient(n):
    res = n
    for p in factorize(n):
        res = res // p * (p - 1)
    return res

def jordan2(n):
    res = n * n
    for p in factorize(n):
        res = res // (p * p) * (p * p - 1)
    return res

def farey_f(n):
    num = 1
    for p in factorize(n):
        num *= (1 - p)
    return Fraction(num, n)

def elem_w(y):
    if A <= y < B:
        return Fraction(1)
    if B <= y < C:
        return Fraction(-1)
    return Fraction(0)

def elem_t(X):
    s = Fraction(0)
    hi = int(C * X) + 2
    for n in range(1, hi + 1):
        w = elem_w(Fraction(n) / X)
        if w != 0:
            s += Fraction(mu(n), n) * w
    return s

def elem_tf(X):
    s = Fraction(0)
    hi = int(C * X) + 2
    for n in range(1, hi + 1):
        w = elem_w(Fraction(n) / X)
        if w != 0:
            s += (farey_f(n) / n) * w
    return s

def farey_flt(v):
    s = Fraction(0)
    n = 1
    while n < v:
        s += farey_f(n)
        n += 1
    return s

def elem_pf(Y):
    return (
        2 * farey_flt(B * Y) / (B * Y)
        - farey_flt(A * Y) / (A * Y)
        - farey_flt(C * Y) / (C * Y)
    )

def elem_qf(Y):
    # Exact integral (1/Y) * int_0^Y elem_tf(t) dt using breakpoints n/A, n/B, n/C
    pts = {Fraction(0), Y}
    hi = int(C * Y) + 2
    for n in range(1, hi + 1):
        for r in (A, B, C):
            p = Fraction(n) / r
            if 0 < p < Y:
                pts.add(p)
    sp = sorted(pts)
    tot = Fraction(0)
    for t0, t1 in zip(sp, sp[1:]):
        mid = (t0 + t1) / 2
        tot += elem_tf(mid) * (t1 - t0)
    return tot / Y

def farey_tail(K, X):
    s = Fraction(0)
    hi = int(C * X) + 2
    for k in range(K + 1, hi + 1):
        m = mu(k)
        if m != 0:
            s += Fraction(m, k * k) * elem_tf(X / k)
    return s

def farey_tail_reg_exact(K, X):
    hi = int(C * X) + 2
    s = Fraction(0)
    for k in range(K + 1, hi + 1):
        m = mu(k)
        if m != 0:
            s += Fraction(m, k * k) * elem_qf(X / k)
    return s

def nat_green_inv(b, d, e):
    s = Fraction(0)
    k0 = math.lcm(d, e)
    for k in range(k0, b + 1, k0):
        mkd = mu(k // d)
        mke = mu(k // e)
        if mkd != 0 and mke != 0:
            s += Fraction(mkd * mke, jordan2(k))
    return 12 * d * e * s

def integrate_piecewise_sq(fn_val, L, extra_pts):
    pts = {Fraction(0), L} | {p for p in extra_pts if 0 < p < L}
    sp = sorted(pts)
    tot = Fraction(0)
    for t0, t1 in zip(sp, sp[1:]):
        mid = (t0 + t1) / 2
        val = fn_val(mid)
        tot += val * val * (t1 - t0)
    return tot

def breakpoints_elem_tf(L):
    pts = set()
    hi = int(C * L) + 2
    for n in range(1, hi + 1):
        for r in (A, B, C):
            pts.add(Fraction(n) / r)
    return pts

def coprime_discrepancy_l2_window(X):
    # Exact L^2 integral of D_X(u) = sum_{q>=2} (W_*(q/X)/q) D_q(u)
    hi = int(C * X) + 2
    active = [(q, elem_w(Fraction(q) / X) / q) for q in range(2, hi + 1) if elem_w(Fraction(q) / X) != 0]
    if not active:
        return Fraction(0)
    # Direct exact Gram formula: sum_{d,e} (W(d/X)/d)(W(e/X)/e) * gcd(d,e)^2/(12 d e)
    # WAIT: compute INDEPENDENTLY directly from Farey points a/q in [0,1]!
    cuts = {Fraction(0), Fraction(1)}
    for q, _ in active:
        for a in range(1, q):
            if math.gcd(a, q) == 1:
                cuts.add(Fraction(a, q))
    sp = sorted(cuts)
    tot = Fraction(0)
    for u0, u1 in zip(sp, sp[1:]):
        mid = (u0 + u1) / 2
        # D_X is piecewise LINEAR with slope -sum_q c_q phi(q) on (u0, u1)
        slope = -sum(c * totient(q) for q, c in active)
        def D_at(u):
            val = Fraction(0)
            for q, c in active:
                cnt = sum(1 for a in range(1, q + 1) if math.gcd(a, q) == 1 and Fraction(a, q) <= u)
                val += c * (cnt - totient(q) * u)
            return val
        y0 = D_at(mid) + slope * (u0 - mid)
        y1 = D_at(mid) + slope * (u1 - mid)
        tot += (u1 - u0) * (y0 * y0 + y0 * y1 + y1 * y1) / 3
    return tot

def window_energy_tf(X):
    hi = int(C * X) + 2
    s = Fraction(0)
    for k in range(1, hi + 1):
        tf = elem_tf(X / k)
        s += Fraction(jordan2(k), k ** 4) * tf * tf
    return s / 12

def window_energy_pq(X, which):
    hi = int(C * X) + 2
    s = Fraction(0)
    for k in range(1, hi + 1):
        val = elem_pf(X / k) if which == "P" else elem_qf(X / k)
        s += Fraction(jordan2(k), k ** 4) * val * val
    return s / 12

def main():
    report = {
        "schema_version": "1.0.0",
        "human_authors": ["Lino Casu", "Carmen Casu"],
        "license": "LicenseRef-ACSL-1.4",
        "method": "Exact fractions.Fraction arithmetic (zero fits)",
        "checks": {},
    }

    # 1. GreenInverseSparsity
    sp_checks = []
    for b in [6, 12, 30, 60]:
        nz = 0
        pos = 0
        neg = 0
        for d in range(1, b + 1):
            for e in range(1, b + 1):
                val = nat_green_inv(b, d, e)
                if val != 0:
                    nz += 1
                    if val > 0:
                        pos += 1
                    else:
                        neg += 1
        f_nz = sum(3 ** omega(k) for k in range(1, b + 1))
        f_diff = sum((-1) ** omega(k) for k in range(1, b + 1))
        assert nz == f_nz, (b, nz, f_nz)
        assert pos - neg == f_diff, (b, pos - neg, f_diff)
        sp_checks.append({
            "b": b, "nonzero": nz, "formula_sum_3_omega": f_nz,
            "pos": pos, "neg": neg, "diff": pos - neg, "formula_sum_neg1_omega": f_diff,
            "zero_fraction": round(1 - nz / (b * b), 6),
        })
    # kappa partial product up to p <= 2000
    kappa = 0.5
    for n in range(2, 2000):
        if len(factorize(n)) == 1 and list(factorize(n).values())[0] == 1:
            kappa *= (1.0 - 3.0 / (n * n) + 2.0 / (n ** 3))
    report["checks"]["green_inverse_sparsity"] = {"exact": sp_checks, "kappa_approx_p_le_2000": round(kappa, 8)}

    # 2. GreenInverseRowEnergy (b = 30, all d = 1..30)
    b = 30
    row_max_err = Fraction(0)
    for d in range(1, b + 1):
        lhs = sum(abs(nat_green_inv(b, d, e)) for e in range(1, b + 1))
        rhs = 12 * d * sum(Fraction(mu(r) ** 2, totient(d * r)) for r in range(1, b // d + 1))
        assert lhs == rhs, (d, lhs, rhs)
        row_max_err = max(row_max_err, abs(lhs - rhs))
    row1 = sum(abs(nat_green_inv(b, 1, e)) for e in range(1, b + 1))
    report["checks"]["green_inverse_row_energy"] = {
        "b": b, "all_rows_exact_match": True, "row_1_exact": str(row1), "row_1_float": round(float(row1), 6)
    }

    # 3. PrimeTensorGlobalCoercivity (primorial b = 30)
    divs = [d for d in range(1, 31) if 30 % d == 0]
    ev_expected = Fraction(1, 12) * Fraction(1, 2) * Fraction(2, 3) * Fraction(4, 5)
    for d in divs:
        s = sum(Fraction(math.gcd(d, e) ** 2, 12 * d * e) * mu(e) for e in divs)
        assert s == ev_expected * mu(d), (d, s, ev_expected * mu(d))
    report["checks"]["primorial_eigenvector"] = {
        "primorial": 30, "divisors_checked": len(divs),
        "eigenvalue_exact": str(ev_expected), "exact_match": True,
    }

    # 4. FareyA11WindowEnergy (independent Farey piecewise integration vs Jordan-Tf formula)
    win_checks = []
    for X in [Fraction(2, 3), Fraction(1), Fraction(10), Fraction(20)]:
        fx_direct = coprime_discrepancy_l2_window(X)
        fx_jordan = window_energy_tf(X)
        tx = elem_t(X)
        eq = (fx_direct == fx_jordan)
        if X == Fraction(2, 3):
            # Demonstrates why elemW(1/X) = 0 is required!
            assert not eq and fx_direct == 0 and tx == -1
        else:
            assert eq, (X, fx_direct, fx_jordan)
            assert float(tx * tx) <= 2 * math.pi ** 2 * float(fx_jordan) + 1e-12
        win_checks.append({
            "X": str(X), "elemW_inv_X": str(elem_w(Fraction(1) / X)),
            "F_X_direct": str(fx_direct), "F_X_jordan": str(fx_jordan),
            "exact_eq": eq, "T_X_sq": str(tx * tx),
            "ratio_Tsq_over_F": None if fx_jordan == 0 else round(float(tx * tx / fx_jordan), 6),
        })
    report["checks"]["farey_a11_window_energy"] = win_checks

    # 5. A11BoundaryDecomposition (exact T_f = P_f + Q_f and tail split)
    bd_checks = []
    for X, K in [(Fraction(10), 3), (Fraction(31, 2), 3), (Fraction(20), 4), (Fraction(40), 6)]:
        tf = elem_tf(X)
        pf = elem_pf(Y=X)
        qf = elem_qf(Y=X)
        assert tf == pf + qf, (X, tf, pf, qf)
        tail = farey_tail(K, X)
        reg = farey_tail_reg_exact(K, X)
        rand = tail - reg
        bd_checks.append({
            "X": str(X), "K": K,
            "Tf_eq_Pf_plus_Qf": True,
            "Tf_float": round(float(tf), 6), "Pf_float": round(float(pf), 6), "Qf_float": round(float(qf), 6),
            "tail_float": round(float(tail), 6), "reg_float": round(float(reg), 6), "rand_float": round(float(rand), 6),
        })
    report["checks"]["a11_boundary_decomposition"] = bd_checks

    # 6. A11FiniteEnergyConservation (exact Hardy conservation for tail)
    cons_checks = []
    for K, L in [(1, Fraction(10)), (3, Fraction(20))]:
        pts = set()
        hi = int(C * L) + 2
        for k in range(K + 1, hi + 1):
            if mu(k) != 0:
                for p in breakpoints_elem_tf(L / k):
                    pts.add(p * k)
        sp = sorted({Fraction(0), L} | {p for p in pts if 0 < p < L})
        lhs = Fraction(0)
        rhs_rand = Fraction(0)
        I_acc = Fraction(0)
        for t0, t1 in zip(sp, sp[1:]):
            mid = (t0 + t1) / 2
            c = farey_tail(K, mid)
            lhs += c * c * (t1 - t0)
            a = I_acc - c * t0
            if a != 0:
                rhs_rand += a * a * (Fraction(1) / t0 - Fraction(1) / t1)
            I_acc += c * (t1 - t0)
        reg_L = I_acc / L
        assert reg_L == farey_tail_reg_exact(K, L)
        rhs_reg = L * reg_L * reg_L
        assert lhs == rhs_rand + rhs_reg, (K, L, lhs, rhs_rand + rhs_reg)
        cons_checks.append({
            "K": K, "L": str(L),
            "lhs_float": round(float(lhs), 9),
            "rhs_rand_float": round(float(rhs_rand), 9),
            "rhs_reg_float": round(float(rhs_reg), 9),
            "exact_match": True,
        })
    report["checks"]["a11_finite_energy_conservation"] = cons_checks

    # 7. FareyCollectiveEnergyFlux (L = 10)
    L = Fraction(10)
    pts_all = set()
    hi = int(C * L) + 2
    for k in range(1, hi + 1):
        for p in breakpoints_elem_tf(L / k):
            pts_all.add(p * k)
    sp = sorted({Fraction(0), L} | {p for p in pts_all if 0 < p < L})
    int_T = Fraction(0)
    int_P = Fraction(0)
    k_max = int(C * L) + 2
    I_acc_k = {k: Fraction(0) for k in range(1, k_max + 1)}
    for t0, t1 in zip(sp, sp[1:]):
        mid = (t0 + t1) / 2
        for k in range(1, k_max + 1):
            w = Fraction(jordan2(k), k ** 4) / 12
            ck = elem_tf(mid / k)
            int_T += w * ck * ck * (t1 - t0)
            ak = I_acc_k[k] - ck * (t0 / k)
            if ak != 0:
                int_P += w * ak * ak * (k * k) * (Fraction(1) / t0 - Fraction(1) / t1)
            I_acc_k[k] += ck * ((t1 - t0) / k)
    term_Q = L * sum((Fraction(jordan2(k), k ** 4) / 12) * (I_acc_k[k] / (L / k)) ** 2 for k in range(1, k_max + 1))
    assert int_T == int_P + term_Q, (int_T, int_P, term_Q)
    report["checks"]["farey_collective_energy_flux"] = {
        "L": "10",
        "int_T_float": round(float(int_T), 9),
        "int_P_float": round(float(int_P), 9),
        "L_Q_float": round(float(term_Q), 9),
        "exact_match": True,
    }

    # 8. FareyA11GroundEnergy coefficient check: int_{6/5}^{15/8} W(y)^2 / y^2 dy = 1/40
    # Wait: (1/A - 1/B) + (1/B - 1/C) = 1/A - 1/C = 5/6 - 8/15 = 9/30 = 3/10;
    # k=1 term is (1/12) * J2(1)/1^4 * (1/X)^2 summed over k in (X/C, X/A]:
    # sum_{X/C < k <= X/A} J2(k)/k^4 -> (1/zeta(3)) * (1/3) * ((C/X)^3 - (A/X)^3) ... wait check exact 1/40!
    c_ground = Fraction(1, 12) * (C - A)
    # Wait: sum_{k} (J_2(k)/k^4) * (1/12) for n=1: 1/X in (1/C, 1/A] => k in (X/C, X/A]? Wait (1/A - 1/C) = 3/10, (3/10)/12 = 1/40!!
    assert Fraction(1, 12) * (1 / A - 1 / C) == Fraction(1, 40)
    zeta3 = sum(1.0 / (n ** 3) for n in range(1, 50000))
    g_checks = {}
    for X_big in [200, 2000]:
        g_sum = 0.0
        for k in range(int(float(A) * X_big) - 1, int(float(C) * X_big) + 2):
            y = k / X_big
            if float(A) <= y < float(C):
                g_sum += jordan2(k) / (k ** 4)
        g_checks[f"X_{X_big}_renorm"] = round((1.0 / 12.0) * g_sum * X_big, 8)
    report["checks"]["farey_a11_ground_energy"] = {
        "exact_coeff": "1/40",
        "limit_float": round(1.0 / (40.0 * zeta3), 8),
        **g_checks,
    }

    # 9. Growing-prime band inclusion check (5/6, 7/8] -> [125/96, 735/512] subset [6/5, 3/2)
    lo_band = C * Fraction(5, 6) ** 2
    hi_band = C * Fraction(7, 8) ** 2
    assert A <= lo_band < hi_band < B
    report["checks"]["growing_prime_band_inclusion"] = {
        "lo_exact": str(lo_band), "hi_exact": str(hi_band),
        "inside_A_B": True,
    }

    out = Path.home().joinpath(".gemini/antigravity/scratch/casu-casu-energy-addendum/G18_NUMERICAL_CHECKS.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    print("ALL_G18_EXACT_RATIONAL_CHECKS_PASS")
    print(json.dumps({k: v if not isinstance(v, list) else f"{len(v)} cases OK" for k, v in report["checks"].items()}, indent=2))

if __name__ == "__main__":
    main()
