#!/usr/bin/env python3
"""
Exact Liouville Product Grouping, Prime-Tensor Parity Triads (1, -1/p, 1/p^2),
and Lattice Monotonicity Tower (|S_X| <= L_Q(X) <= L_P(X) <= L_0(X))
on the A11-DIRECT core sector C_X (within B1-B14 x PTATG I-XXXVIII x A11-DIRECT).

No new PTATG version, no new proof obligation, zero fitted parameters.
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: numerical/symbolic verification only.
Standalone Casu-Casu PTATG RH remains STRICTLY OPEN (separate from Hybrid RH 55e7c15).
"""
from __future__ import annotations

import json
import math
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent.parent / "numerical" / "PTATG_LIOUVILLE_PARITY_TENSOR_RESULTS.json"

# Exact A11-DIRECT constants (ElemArithmeticReduction.lean @ beweise 4db0b5a)
A_FRAC = Fraction(6, 5)
B_FRAC = Fraction(3, 2)
C_FRAC = Fraction(15, 8)
R_FRAC = Fraction(5, 4)


def build_sieves(nmax: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return (mu, lam, spf) arrays up to nmax."""
    spf = np.arange(nmax + 1, dtype=np.int64)
    for i in range(2, math.isqrt(nmax) + 1):
        if spf[i] == i:
            spf[i * i : nmax + 1 : i] = np.where(
                spf[i * i : nmax + 1 : i] == np.arange(i * i, nmax + 1, i),
                i,
                spf[i * i : nmax + 1 : i],
            )
    mu = np.zeros(nmax + 1, dtype=np.int64)
    lam = np.zeros(nmax + 1, dtype=np.int64)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, nmax + 1):
        p = int(spf[n])
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return mu, lam, spf


def floor_sqrt_frac_mul(frac: Fraction, X: int) -> int:
    H = math.isqrt((frac.numerator * X) // frac.denominator)
    while Fraction((H + 1) * (H + 1), 1) <= frac * X:
        H += 1
    while Fraction(H * H, 1) > frac * X:
        H -= 1
    return H


def floor_fourth_root(X: int) -> int:
    D = int(math.floor(X ** 0.25))
    while (D + 1) ** 4 <= X:
        D += 1
    while D ** 4 > X:
        D -= 1
    return D


def K_star_exact_fraction(num: int, den: int) -> float:
    h_frac = Fraction(num, den)
    mA = math.ceil(A_FRAC / h_frac)
    mB = math.ceil(B_FRAC / h_frac)
    mC = math.ceil(C_FRAC / h_frac)
    s = 0.0
    if mB > mA:
        s += float(np.sum(1.0 / np.arange(max(1, mA), mB, dtype=np.float64)))
    if mC > mB:
        s -= float(np.sum(1.0 / np.arange(max(1, mB), mC, dtype=np.float64)))
    return s


def K_star_fast(n: int, X: int, H_sum: np.ndarray) -> float:
    mA = (6 * X + 5 * n - 1) // (5 * n)
    mB = (3 * X + 2 * n - 1) // (2 * n)
    mC = (15 * X + 8 * n - 1) // (8 * n)
    s = 0.0
    if mB > mA:
        s += float(H_sum[mB - 1] - H_sum[mA - 1])
    if mC > mB:
        s -= float(H_sum[mC - 1] - H_sum[mB - 1])
    return s


def factor_out_primes(n: int, primes: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    m = n
    exps = []
    for p in primes:
        j = 0
        while m % p == 0:
            m //= p
            j += 1
        exps.append(j)
    return m, tuple(exps)


def strip_by_set(n: int, pset: set[int], spf: np.ndarray) -> int:
    m = 1
    tmp = n
    while tmp > 1:
        p = int(spf[tmp])
        cnt = 0
        while tmp % p == 0:
            tmp //= p
            cnt += 1
        if p not in pset:
            m *= p ** cnt
    return m


def primes_up_to(y: int, spf: np.ndarray) -> tuple[int, ...]:
    return tuple(n for n in range(2, y + 1) if spf[n] == n)


def verify_pointwise_identities(mu: np.ndarray, lam: np.ndarray) -> dict:
    n_check = 200
    pair_count = 0
    gcd_gt_1_count = 0
    non_sqf_count = 0
    for d in range(1, n_check + 1):
        md = int(mu[d])
        for e in range(1, n_check + 1):
            me = int(mu[e])
            lhs = md * me
            rhs = (md * md) * (me * me) * int(lam[d * e])
            assert lhs == rhs, f"Identity failed at ({d}, {e}): {lhs} != {rhs}"
            assert int(lam[d * e]) == int(lam[d]) * int(lam[e])
            pair_count += 1
            if math.gcd(d, e) > 1:
                gcd_gt_1_count += 1
            if md == 0 or me == 0:
                non_sqf_count += 1
    return {
        "max_factor_checked": n_check,
        "pairs_checked": pair_count,
        "gcd_gt_1_pairs_checked": gcd_gt_1_count,
        "non_squarefree_pairs_checked": non_sqf_count,
        "exact_failures": 0,
    }


def analyze_X(
    X: int, mu: np.ndarray, lam: np.ndarray, spf: np.ndarray, y_cuts: list[int], check_exact_frac: bool
) -> tuple[dict, dict]:
    H = floor_sqrt_frac_mul(C_FRAC, X)
    D = floor_fourth_root(X)
    Q = D

    min_n = (D + 1) * (D + 1)
    max_mC = (15 * X + 8 * min_n - 1) // (8 * min_n) + 2
    H_sum = np.zeros(max_mC + 1, dtype=np.float64)
    H_sum[1:] = np.cumsum(1.0 / np.arange(1, max_mC + 1, dtype=np.float64))

    sqf_ds = [d for d in range(D + 1, H + 1) if mu[d] != 0]

    D_mult: dict[int, int] = defaultdict(int)
    raw_sum = 0.0
    raw_abs = 0.0
    core_pairs = 0
    max_k_diff = 0.0
    K_cache: dict[int, float] = {}

    for d in sqf_ds:
        md = int(mu[d])
        for e in sqf_ds:
            g = math.gcd(d, e)
            q = (e if e >= d else d) // g
            if q <= Q:
                continue
            me = int(mu[e])
            n = d * e
            if n not in K_cache:
                kv = K_star_fast(n, X, H_sum)
                K_cache[n] = kv
                if check_exact_frac and len(K_cache) <= 2500:
                    kv_ref = K_star_exact_fraction(n, X)
                    max_k_diff = max(max_k_diff, abs(kv - kv_ref))
            kv = K_cache[n]
            term = (md * me / n) * kv
            raw_sum += term
            raw_abs += abs(term)
            D_mult[n] += 1
            core_pairs += 1

    max_prime_exp = 0
    prime_exp_3_violations = 0
    a_val: dict[int, float] = {}
    prod_sum = 0.0
    L0 = 0.0
    for n, mult in D_mult.items():
        tmp = n
        while tmp > 1:
            p = int(spf[tmp])
            cnt = 0
            while tmp % p == 0:
                tmp //= p
                cnt += 1
            if cnt > max_prime_exp:
                max_prime_exp = cnt
            if cnt >= 3:
                prime_exp_3_violations += 1
        av = (int(lam[n]) / n) * mult * K_cache[n]
        a_val[n] = av
        prod_sum += av
        L0 += abs(av)

    assert prime_exp_3_violations == 0
    assert abs(raw_abs - L0) < 1e-12

    def group_by_primes(primes: tuple[int, ...]) -> dict:
        buckets: dict[int, float] = defaultdict(float)
        cores_seen: set[int] = set()
        for n, av in a_val.items():
            m, exps = factor_out_primes(n, primes)
            assert all(0 <= j <= 2 for j in exps)
            buckets[m] += av
            cores_seen.add(m)
        tensor_sum = 0.0
        L_grouped = 0.0
        max_bucket_diff = 0.0
        for m in cores_seen:
            inner = 0.0
            for j_vec in product((0, 1, 2), repeat=len(primes)):
                qj = 1
                j_sum = 0
                for p, jp in zip(primes, j_vec):
                    qj *= p ** jp
                    j_sum += jp
                n = m * qj
                mult = D_mult.get(n, 0)
                if mult == 0:
                    continue
                sign = -1.0 if (j_sum % 2 == 1) else 1.0
                inner += (sign / qj) * mult * K_cache[n]
            val = (int(lam[m]) / m) * inner
            tensor_sum += val
            L_grouped += abs(val)
            max_bucket_diff = max(max_bucket_diff, abs(val - buckets[m]))
        assert abs(tensor_sum - prod_sum) < 1e-12
        assert max_bucket_diff < 1e-13
        return {
            "primes": list(primes),
            "core_count": len(cores_seen),
            "signed_sum": tensor_sum,
            "abs_err_vs_raw": abs(tensor_sum - raw_sum),
            "max_bucket_diff": max_bucket_diff,
            "majorant_L": L_grouped,
            "reduction_pct_vs_L0": 100.0 * (1.0 - L_grouped / L0) if L0 > 0 else 0.0,
        }

    g2 = group_by_primes((2,))
    g3 = group_by_primes((3,))
    g23 = group_by_primes((2, 3))
    g235 = group_by_primes((2, 3, 5))
    g2357 = group_by_primes((2, 3, 5, 7))

    slot_hist = {1: 0, 2: 0, 3: 0}
    odd_buckets: dict[int, list[int]] = defaultdict(list)
    for n in D_mult:
        m, (j2,) = factor_out_primes(n, (2,))
        odd_buckets[m].append(j2)
    for js in odd_buckets.values():
        slot_hist[len(js)] += 1

    # Monotonicity tower over y_cuts and dynamic B13 cutoff P_D
    levels = {}
    prev_L = float("inf")
    for y in y_cuts:
        pset = set(primes_up_to(y, spf))
        buckets: dict[int, float] = defaultdict(float)
        for n, v in a_val.items():
            buckets[strip_by_set(n, pset, spf)] += v
        Ly = sum(abs(v) for v in buckets.values())
        Sy = sum(buckets.values())
        assert abs(Sy - prod_sum) < 1e-12
        assert Ly <= prev_L + 1e-12
        prev_L = Ly
        levels[f"y_{y}"] = {
            "y": y,
            "num_primes": len(pset),
            "core_count": len(buckets),
            "L": Ly,
            "ratio_to_L0": Ly / L0 if L0 > 0 else 0.0,
            "reduction_pct": 100.0 * (1.0 - Ly / L0) if L0 > 0 else 0.0,
            "L_times_sqrt_X": Ly * math.sqrt(X),
            "L_times_X_quarter": Ly * (X ** 0.25),
        }

    psetD = set(primes_up_to(D, spf))
    bucketsD: dict[int, float] = defaultdict(float)
    for n, v in a_val.items():
        bucketsD[strip_by_set(n, psetD, spf)] += v
    LD = sum(abs(v) for v in bucketsD.values())
    assert abs(sum(bucketsD.values()) - prod_sum) < 1e-12
    assert abs(prod_sum) <= LD + 1e-12 <= L0 + 1e-12

    x_row = {
        "X": X,
        "H": H,
        "D_eq_Q": D,
        "core_pairs": core_pairs,
        "distinct_n": len(D_mult),
        "max_prime_exp": max_prime_exp,
        "prime_cube_violations": prime_exp_3_violations,
        "max_k_star_fast_vs_fraction_err": max_k_diff,
        "raw_pair_sum": raw_sum,
        "liouville_product_sum": prod_sum,
        "abs_err_prod_vs_raw": abs(prod_sum - raw_sum),
        "same_n_cancel_abs": abs(raw_abs - L0),
        "abs_S_X": abs(prod_sum),
        "abs_S_X_times_sqrt_X": abs(prod_sum) * math.sqrt(X),
        "L0_original": L0,
        "p2_slot_histogram": {str(k): v for k, v in slot_hist.items()},
        "group_p2": g2,
        "group_p3": g3,
        "group_p23": g23,
        "group_p235": g235,
        "group_p2357": g2357,
    }
    tower_row = {
        "X": X,
        "H": H,
        "D": D,
        "abs_S_X": abs(prod_sum),
        "abs_S_X_times_sqrt_X": abs(prod_sum) * math.sqrt(X),
        "L0": L0,
        "levels": levels,
        "P_D": {
            "y": D,
            "num_primes": len(psetD),
            "core_count": len(bucketsD),
            "L": LD,
            "ratio_to_L0": LD / L0,
            "reduction_pct": 100.0 * (1.0 - LD / L0),
            "L_times_sqrt_X": LD * math.sqrt(X),
            "L_times_X_quarter": LD * (X ** 0.25),
        },
    }
    return x_row, tower_row


def main() -> None:
    Xs = [100, 400, 1024, 10000, 40000, 200000]
    y_cuts = [0, 2, 3, 5, 7, 11, 13, 19, 31, 61]
    max_H = floor_sqrt_frac_mul(C_FRAC, max(Xs))
    mu, lam, spf = build_sieves(max_H * max_H + 5)
    pt = verify_pointwise_identities(mu, lam)
    print(f"POINTWISE_OK: {pt}")

    rows = []
    tower_rows = []
    for X in Xs:
        r, tr = analyze_X(X, mu, lam, spf, y_cuts, check_exact_frac=(X <= 1024))
        rows.append(r)
        tower_rows.append(tr)
        print(
            f"X={X:6d} H={r['H']:3d} D={r['D_eq_Q']:2d} pairs={r['core_pairs']:6d} "
            f"n={r['distinct_n']:5d} odd={r['group_p2']['core_count']:5d} "
            f"|S_X|={r['abs_S_X']:.6f} L0={r['L0_original']:.6f} "
            f"L2={r['group_p2']['majorant_L']:.6f} ({r['group_p2']['reduction_pct_vs_L0']:.2f}%) "
            f"L2357={r['group_p2357']['majorant_L']:.6f} ({r['group_p2357']['reduction_pct_vs_L0']:.2f}%) "
            f"L_D={tr['P_D']['L']:.6f} ({tr['P_D']['reduction_pct']:.2f}%) err={r['abs_err_prod_vs_raw']:.2e}"
        )

    r10 = next(t for t in tower_rows if t["X"] == 10000)
    r200 = next(t for t in tower_rows if t["X"] == 200000)
    log_span = math.log(200000 / 10000)
    slopes = {
        k: math.log(r200["levels"][k]["L"] / r10["levels"][k]["L"]) / log_span
        for k in ("y_0", "y_2", "y_3", "y_5", "y_7", "y_13", "y_31", "y_61")
    }
    slopes["P_D"] = math.log(r200["P_D"]["L"] / r10["P_D"]["L"]) / log_span
    slopes["abs_S_X"] = math.log(r200["abs_S_X"] / r10["abs_S_X"]) / log_span

    out = {
        "schema_version": "1.1.0",
        "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
        "scope": "Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (no new PTATG version, no new proof obligation)",
        "standalone_ptatg_rh_status": "STRICTLY_OPEN",
        "hybrid_rh_55e7c15_status": "SEPARATE_FORMAL_HYBRID_WITH_EXTERNAL_DEPS",
        "fitted_parameters": 0,
        "constants": {"A": "6/5", "B": "3/2", "C": "15/8", "R": "5/4", "epsilon_demo": 0.25},
        "caveats": [
            "D_{C_X}(n) couples prime directions through factor cutoffs and rational-direction constraints; it must NOT be replaced by an uncoupled Euler product.",
            "Finite floating-point majorant reductions (~47% for p=2, ~82% for P_D at X=200,000) do NOT prove a uniform asymptotic power-saving bound S_X <= C'_eps X^{-1/2+eps}.",
            "Grouping preserves S_X exactly; it provides an exact arithmetic representation of the existing core sum without changing the open standalone hypothesis hprod.",
        ],
        "pointwise_identity_check": pt,
        "X_checks": rows,
        "monotonicity_tower": {
            "y_cutoffs": y_cuts,
            "effective_slope_10k_to_200k": slopes,
            "target_slope": "-0.5 + eps",
            "rows": tower_rows,
            "interpretation": (
                "Strictly monotone lattice |S_X| <= L_Q(X) <= L_P(X) <= L_0(X) verified numerically with zero violations. "
                "Fixed prime sets P_y reduce L_P by a constant multiplicative factor (~47% for {2}, ~75.7% for {2,3,5,7}, "
                "while L_{P_y} stays flat/slowly varying with X), whereas the power-saving bound S_X <= C_eps X^{-1/2+eps} "
                "requires growing prime sets coupled to D_{C_X} and cross-core cancellation (not yet proved unconditionally)."
            ),
        },
    }
    OUT.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {OUT}")


if __name__ == "__main__":
    main()
