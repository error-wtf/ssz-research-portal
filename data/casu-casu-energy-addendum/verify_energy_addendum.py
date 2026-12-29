#!/usr/bin/env python3
"""Reproducible exact rational and numeric verification for Casu-Casu Energy Addendum (Modules 1-10).
Human research authors: Carmen Casu & Lino Philipp Casu.
"""
import cmath, json, math
from fractions import Fraction

def sieve_mobius(n):
    mu = [1] * (n + 1)
    mu[0] = 0
    is_prime = [True] * (n + 1)
    for p in range(2, n + 1):
        if is_prime[p]:
            for k in range(p, n + 1, p):
                is_prime[k] = False
                mu[k] *= -1
            p2 = p * p
            for k in range(p2, n + 1, p2):
                mu[k] = 0
    return mu

def sieve_tau(n):
    tau = [0] * (n + 1)
    for d in range(1, n + 1):
        for k in range(d, n + 1, d):
            tau[k] += 1
    return tau

MU = sieve_mobius(200000)
M_PREF = [0] * (len(MU))
for i in range(1, len(MU)):
    M_PREF[i] = M_PREF[i - 1] + MU[i]

def shell_energy_exact(h, a):
    """Exact rational Q_h(a) via local prefix identity."""
    s = Fraction(0)
    pref = Fraction(0)
    for k in range(h - 1):
        pref += a[k]
        qk = Fraction(1, (h + k + 1) ** 2)
        qk1 = Fraction(1, (h + k + 2) ** 2)
        s += pref * pref * (qk - qk1)
    pref += a[h - 1]
    s += pref * pref * Fraction(1, (2 * h) ** 2)
    return s

def block_avg_exact(h, L, a):
    c = [Fraction(0)] * h
    for b in range(0, h, L):
        hi = min(h, b + L)
        avg = sum(a[b:hi], Fraction(0)) / (hi - b)
        for i in range(b, hi):
            c[i] = avg
    return c

# 1. Exact rational trapezoid + endpoint-corrected budget tests (h=1..30)
exact_ok = 0
exact_total = 0
for h in range(1, 31):
    L = math.isqrt(h - 1) + 1  # ceil(sqrt(h))
    a = [Fraction(MU[h + k + 1]) for k in range(h)]
    c = block_avg_exact(h, L, a)
    Qc = shell_energy_exact(h, c)
    # Block endpoints
    xs = list(range(0, h, L)) + [h]
    S = [sum(a[:x], Fraction(0)) for x in xs]
    T_sum = Fraction(0)
    pref = Fraction(0)
    for t in range(1, h):
        pref += c[t - 1]
        T_sum += pref * pref
    T_sum += S[-1] * S[-1] / 2
    T_formula = Fraction(0)
    B = Fraction(0)
    for j in range(len(xs) - 1):
        ell = xs[j + 1] - xs[j]
        U, V = S[j], S[j + 1]
        T_formula += Fraction(ell, 3) * (U * U + U * V + V * V) + (V - U) * (V - U) / Fraction(6 * ell)
        B += ell * (U * U + V * V)
    assert T_sum == T_formula, f"Trapezoid mismatch h={h}"
    lo = B / Fraction(24 * h ** 3) + S[-1] ** 2 / Fraction(8 * h ** 2)
    hi = B / Fraction(h ** 3) + S[-1] ** 2 / Fraction(4 * h ** 2)
    assert lo <= Qc <= hi, f"Budget mismatch h={h}: {lo} <= {Qc} <= {hi}"
    exact_ok += 1
    exact_total += 1

# h=1 counterexample
assert shell_energy_exact(1, [Fraction(1)]) == Fraction(1, 4)

# 2. Fast float shell energy split for h = 100, 1000, 10000, 50000, 100000
def shell_energy_fast(h, a):
    s = 0.0
    pref = 0.0
    for k in range(h - 1):
        pref += a[k]
        t = h + k + 1
        qk = 1.0 / (t * t)
        qk1 = 1.0 / ((t + 1) * (t + 1))
        s += pref * pref * (qk - qk1)
    pref += a[h - 1]
    s += pref * pref / (4.0 * h * h)
    return s

def block_split_fast(h):
    L = math.isqrt(h - 1) + 1
    a = [float(MU[h + k + 1]) for k in range(h)]
    c = [0.0] * h
    r = [0.0] * h
    xs = list(range(0, h, L)) + [h]
    B = 0.0
    S_prev = 0.0
    pref_a = 0.0
    for j in range(len(xs) - 1):
        lo_i, hi_i = xs[j], xs[j + 1]
        ell = hi_i - lo_i
        blk_sum = sum(a[lo_i:hi_i])
        avg = blk_sum / ell
        for i in range(lo_i, hi_i):
            c[i] = avg
            r[i] = a[i] - avg
        pref_a += blk_sum
        B += ell * (S_prev * S_prev + pref_a * pref_a)
        S_prev = pref_a
    Sk = S_prev
    Qmu = shell_energy_fast(h, a)
    Qc = shell_energy_fast(h, c)
    Qr = shell_energy_fast(h, r)
    return {
        "h": h, "L": L, "blocks": len(xs) - 1,
        "Q_mu": Qmu, "Q_c": Qc, "Q_r": Qr,
        "Q_r_share_pct": (100.0 * Qr / Qmu) if Qmu > 0 else 0.0,
        "h_Q_mu": h * Qmu, "h_Q_c": h * Qc, "h_Q_r": h * Qr,
        "B_over_h3": B / (h ** 3), "Sk2_over_h2": (Sk * Sk) / (h * h),
        "Sk": int(round(Sk)),
        "budget_lower": B / (24.0 * h ** 3) + (Sk * Sk) / (8.0 * h ** 2),
        "budget_upper": B / (h ** 3) + (Sk * Sk) / (4.0 * h ** 2),
        "budget_holds": (B / (24.0 * h ** 3) + (Sk * Sk) / (8.0 * h ** 2) <= Qc <= B / (h ** 3) + (Sk * Sk) / (4.0 * h ** 2)),
        "high_freq_8_over_h_holds": (Qr <= 8.0 / h),
    }

shell_splits = [block_split_fast(h) for h in [100, 1000, 10000, 50000, 100000]]
assert all(row["budget_holds"] and row["high_freq_8_over_h_holds"] for row in shell_splits)

# 3. Exact Farey-Ramanujan verification (h=10, b=20 and h=50, b=100)
TAU = sieve_tau(2000)
def ramanujan_coeff(h, b, r):
    s = 0
    d = 1
    while d * d <= r:
        if r % d == 0:
            if d <= b:
                s += d * (M_PREF[b // d] - M_PREF[h // d])
            d2 = r // d
            if d2 != d and d2 <= b:
                s += d2 * (M_PREF[b // d2] - M_PREF[h // d2])
        d += 1
    return s

def farey_exact_first_fourier(h, b):
    # Exact analytic integral of D_b(u) * exp(2*pi*i*u) over [0,1]
    val = 0j
    for q in range(h + 1, b + 1):
        c1 = sum(cmath.exp(2j * math.pi * a / q) for a in range(1, q + 1) if math.gcd(a, q) == 1)
        phi = sum(1 for a in range(1, q + 1) if math.gcd(a, q) == 1)
        val += ((phi - c1) - phi) / (2j * math.pi)
    expected = -(M_PREF[b] - M_PREF[h]) / (2j * math.pi)
    return abs(val - expected), abs(val), abs(M_PREF[b] - M_PREF[h]) / (2 * math.pi)

farey_checks = []
for (h, b) in [(10, 20), (25, 50), (50, 100)]:
    err, lhs, rhs = farey_exact_first_fourier(h, b)
    assert err < 1e-12
    c1 = ramanujan_coeff(h, b, 1)
    assert c1 == M_PREF[b] - M_PREF[h]
    max_ratio = 0.0
    for r in range(1, 500):
        cr = ramanujan_coeff(h, b, r)
        bound = 3 * h * TAU[r]
        assert abs(cr) <= bound
        max_ratio = max(max_ratio, abs(cr) / bound)
    tail = sum((ramanujan_coeff(h, b, r) ** 2) / (r * r) for r in range(h + 1, 2001))
    farey_checks.append({
        "h": h, "b": b, "M_diff": M_PREF[b] - M_PREF[h],
        "first_fourier_err": err, "first_fourier_mag": lhs,
        "max_abs_C_over_3h_tau": round(max_ratio, 6),
        "tail_h_to_2000": round(tail, 6),
        "tail_over_h": round(tail / h, 6),
    })

out = {
    "schema_version": "1.0.0",
    "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
    "exact_rational_trapezoid_and_budget_checks": f"{exact_ok}/{exact_total} PASS (h=1..30, exact Fraction)",
    "endpoint_counterexample_h1": {"interior_sum": 0, "Q_1_c": "1/4"},
    "shell_energy_splits": shell_splits,
    "farey_ramanujan_checks": farey_checks,
}
with open("ENERGY_NUMERICAL_CHECKS.json", "w") as f:
    json.dump(out, f, indent=2)
print(json.dumps(out, indent=2))
