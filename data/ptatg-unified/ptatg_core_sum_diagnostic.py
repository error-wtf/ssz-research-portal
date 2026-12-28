#!/usr/bin/env python3
"""
Deep diagnostic of the SINGLE open Casu-Casu inequality strictly inside
B1-B14 x PTATG I-XXXVIII x A11-DIRECT:
    S_X = sum_{(d,e) in C_X} (mu(d)mu(e)/(de)) K_*(de/X) <= C'_eps X^{-1/2 + eps}.

Measures (zero fits, zero external RH bounds):
  1. Actual one-sided scaling of S_X, S_X*sqrt(X), and L_0, L_2, L_D over dense X in [100, 200000].
  2. Exact per-prime shrinkage ratios rho_q = L_{P_q}(X) / L_{P_{q-}}(X) across primes q <= 97 at X=200000
     (testing logarithmic vs sub-exponential vs power-saving behavior of the triad lattice).
  3. Exact coprime-core decomposition (PTATG IX: d=ga, e=gb, gcd(a,b)=1) by g = gcd(d,e).
  4. Exact weighted partial-sum profile M_{C_X}(u) = sum_{n <= u} (lambda(n)/n) D_{C_X}(n)
     and exact Type-II Cauchy-Schwarz diagonal vs off-diagonal energy.
  5. Exact B14-style inner-sum RMS: max_d & L2-norm of sum_e (mu(e)/e) K_*(de/X).
  6. Exact coupled vs uncoupled D_{C_X} test (shows quantitatively how cutoffs couple primes).

Human Research Authors: Carmen Casu & Lino Philipp Casu.
"""
from __future__ import annotations

import json
import math
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ptatg_liouville_parity_tensor as base

OUT = Path(__file__).resolve().parent.parent / "numerical" / "PTATG_CORE_SUM_DIAGNOSTIC.json"


def compute_core_dict(X: int, mu: np.ndarray, lam: np.ndarray):
    H = base.floor_sqrt_frac_mul(base.C_FRAC, X)
    D = base.floor_fourth_root(X)
    min_n = (D + 1) ** 2
    max_mC = (15 * X + 8 * min_n - 1) // (8 * min_n) + 2
    H_sum = np.zeros(max_mC + 1, dtype=np.float64)
    H_sum[1:] = np.cumsum(1.0 / np.arange(1, max_mC + 1, dtype=np.float64))
    sqf_ds = [d for d in range(D + 1, H + 1) if mu[d] != 0]
    D_mult: dict[int, int] = defaultdict(int)
    K_cache: dict[int, float] = {}
    g_contrib: dict[int, float] = defaultdict(float)
    g_abs: dict[int, float] = defaultdict(float)
    inner_by_d: dict[int, float] = {}
    diag_sq = 0.0
    for d in sqf_ds:
        md = int(mu[d])
        s_e = 0.0
        for e in sqf_ds:
            g = math.gcd(d, e)
            q = (e if e >= d else d) // g
            if q <= D:
                continue
            me = int(mu[e])
            n = d * e
            if n not in K_cache:
                K_cache[n] = base.K_star_fast(n, X, H_sum)
            kv = K_cache[n]
            term = (md * me / n) * kv
            D_mult[n] += 1
            g_contrib[g] += term
            g_abs[g] += abs(term)
            s_e += (me / e) * kv
            diag_sq += (1.0 / d) * (kv / e) ** 2
        inner_by_d[d] = s_e
    a_val = {n: (int(lam[n]) / n) * mult * K_cache[n] for n, mult in D_mult.items()}
    return H, D, D_mult, K_cache, a_val, g_contrib, g_abs, inner_by_d, diag_sq, sqf_ds


def main() -> None:
    Xs_scan = [
        100, 200, 400, 700, 1024, 1600, 2500, 4000, 6400, 10000,
        16000, 25000, 40000, 65000, 100000, 150000, 200000,
    ]
    max_H = base.floor_sqrt_frac_mul(base.C_FRAC, max(Xs_scan))
    mu, lam, spf = base.build_sieves(max_H * max_H + 5)

    scan_rows = []
    print("=== 1. One-sided S_X scaling scan (X = 100 .. 200,000) ===")
    for X in Xs_scan:
        H, D, D_mult, K_cache, a_val, g_contrib, g_abs, inner_by_d, diag_sq, sqf_ds = compute_core_dict(X, mu, lam)
        S_X = sum(a_val.values())
        L0 = sum(abs(v) for v in a_val.values())
        # L_2 and L_D
        b2: dict[int, float] = defaultdict(float)
        bD: dict[int, float] = defaultdict(float)
        pset2 = {2}
        psetD = set(base.primes_up_to(D, spf))
        for n, v in a_val.items():
            b2[base.strip_by_set(n, pset2, spf)] += v
            bD[base.strip_by_set(n, psetD, spf)] += v
        L2 = sum(abs(v) for v in b2.values())
        LD = sum(abs(v) for v in bD.values())

        # Type-II Cauchy-Schwarz: |S_X|^2 <= (sum mu(d)^2/d) * (sum (1/d) |inner_e(d)|^2)
        W_d = sum(1.0 / d for d in sqf_ds)
        cs_rhs_inner = sum((inner_by_d[d] ** 2) / d for d in sqf_ds)
        cs_bound = math.sqrt(W_d * cs_rhs_inner)
        cs_diag_bound = math.sqrt(W_d * diag_sq)
        max_inner_d_sqrtX = max(abs(v) * math.sqrt(X) for v in inner_by_d.values())
        # Weighted partial sum M_{C_X}(n) max
        ns_sorted = sorted(a_val.keys())
        # Cumulative of (lambda(n)/n) * D_{C_X}(n)
        cum_d = 0.0
        max_cum_d = 0.0
        for n in ns_sorted:
            cum_d += (int(lam[n]) / n) * D_mult[n]
            if abs(cum_d) > max_cum_d:
                max_cum_d = abs(cum_d)

        # g=1 coprime share
        g1_signed = g_contrib.get(1, 0.0)
        g1_abs = g_abs.get(1, 0.0)
        row = {
            "X": X, "H": H, "D": D,
            "S_X": S_X,
            "S_X_sqrt_X": S_X * math.sqrt(X),
            "abs_S_X_sqrt_X": abs(S_X) * math.sqrt(X),
            "L0": L0, "L2": L2, "LD": LD,
            "LD_over_L0": LD / L0,
            "g1_signed_share": g1_signed,
            "g1_abs_share_of_L0": g1_abs / L0,
            "cs_bound": cs_bound,
            "cs_diag_bound": cs_diag_bound,
            "cs_inner_over_diag": cs_rhs_inner / diag_sq if diag_sq > 0 else 0.0,
            "cs_inner_times_X": cs_rhs_inner * X,
            "max_inner_d_sqrtX": max_inner_d_sqrtX,
            "max_cum_lam_D_over_n": max_cum_d,
            "final_cum_lam_D_over_n": cum_d,
        }
        scan_rows.append(row)
        print(
            f"X={X:6d} S_X={S_X:+.6f} S_X√X={S_X*math.sqrt(X):+7.3f} "
            f"L_D={LD:.5f} CS={cs_bound:.5f} CS_diag={cs_diag_bound:.5f} "
            f"in/diag={row['cs_inner_over_diag']:.4f} in*X={cs_rhs_inner*X:6.1f} "
            f"g1_abs%={100*g1_abs/L0:4.1f} max|ΣλD/n|={max_cum_d:.5f}"
        )

    # 2. Per-prime shrinkage ratio at X = 200,000 across primes q <= 97
    print("\n=== 2. Per-prime shrinkage ratio rho_q = L_{P_q}/L_{P_{q-}} at X = 200,000 ===")
    X = 200000
    H, D, D_mult, K_cache, a_val, g_contrib, g_abs, inner_by_d, diag_sq, sqf_ds = compute_core_dict(X, mu, lam)
    L0 = sum(abs(v) for v in a_val.values())
    S_X = sum(a_val.values())
    primes97 = list(base.primes_up_to(97, spf))
    pset: set[int] = set()
    prev_L = L0
    prime_steps = []
    # Also compute uncoupled heuristic (1 - 1/q) product and (1 - 1/(q+1))
    prod_euler = 1.0
    for q in primes97:
        pset.add(q)
        buckets: dict[int, float] = defaultdict(float)
        for n, v in a_val.items():
            buckets[base.strip_by_set(n, pset, spf)] += v
        Lq = sum(abs(v) for v in buckets.values())
        rho = Lq / prev_L
        drop = 1.0 - rho
        prod_euler *= (1.0 - 1.0 / q)
        c_eff = drop * q
        prime_steps.append({
            "q": q,
            "core_count": len(buckets),
            "L_q": Lq,
            "L_q_over_L0": Lq / L0,
            "rho_q": rho,
            "drop_q": drop,
            "drop_times_q": c_eff,
            "drop_times_sqrt_q": drop * math.sqrt(q),
            "euler_prod_1_minus_1_over_q": prod_euler,
        })
        if q <= 31 or q in (41, 53, 67, 83, 97):
            print(
                f"  q={q:2d} cores={len(buckets):5d} L_q={Lq:.5f} ({Lq/L0:.4f}*L0) "
                f"rho={rho:.4f} drop*q={c_eff:.3f} drop*√q={drop*math.sqrt(q):.3f} "
                f"Π(1-1/p)={prod_euler:.4f}"
            )
        prev_L = Lq

    # 3. Single-prime standalone gain (grouping by {q} only, NOT cumulative) at X = 200,000
    print("\n=== 3. Single-prime standalone reduction 1 - L_{q}/L_0 at X = 200,000 ===")
    single_prime = []
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 71, 97):
        bq: dict[int, float] = defaultdict(float)
        for n, v in a_val.items():
            bq[base.strip_by_set(n, {q}, spf)] += v
        Lq = sum(abs(v) for v in bq.values())
        drop = 1.0 - Lq / L0
        single_prime.append({"q": q, "L_q": Lq, "drop": drop, "drop_times_q": drop * q})
        print(f"  single q={q:2d}: 1 - L_q/L_0 = {drop:.5f}, drop*q = {drop*q:.3f}")

    # 4. Exact n/X shell decomposition at X = 200,000
    print("\n=== 4. Shell decomposition in y = n/X at X = 200,000 ===")
    shell_edges = [0.0, 0.01, 0.03, 0.1, 0.3, 0.6, 1.0, 1.2, 1.5, 2.0]
    shells = []
    for lo, hi in zip(shell_edges[:-1], shell_edges[1:]):
        ns = [n for n in a_val if lo <= n / X < hi]
        s_val = sum(a_val[n] for n in ns)
        l_val = sum(abs(a_val[n]) for n in ns)
        k_vals = [K_cache[n] for n in ns]
        shells.append({
            "lo": lo, "hi": hi,
            "count_n": len(ns),
            "signed_sum": s_val,
            "L0_share": l_val,
            "cancel_ratio": abs(s_val) / l_val if l_val > 0 else 0.0,
            "mean_abs_K": float(np.mean(np.abs(k_vals))) if k_vals else 0.0,
        })
        print(
            f"  y∈[{lo:4.2f},{hi:4.2f}): #n={len(ns):5d} S={s_val:+.6f} "
            f"L0={l_val:.5f} |S|/L0={shells[-1]['cancel_ratio']:.4f} mean|K|={shells[-1]['mean_abs_K']:.4f}"
        )

    # 5. Exact coupled vs uncoupled D_{C_X} diagnostic at X = 200,000 for p = 2 triad
    # Count how many odd cores m have slots {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}
    slot_patterns: dict[str, int] = defaultdict(int)
    odd_slots: dict[int, set[int]] = defaultdict(set)
    for n in D_mult:
        m, (j2,) = base.factor_out_primes(n, (2,))
        odd_slots[m].add(j2)
    for m, js in odd_slots.items():
        slot_patterns[",".join(str(x) for x in sorted(js))] += 1
    print("\n=== 5. p=2 slot coupling patterns at X = 200,000 ===")
    print(" ", dict(sorted(slot_patterns.items())))

    # Check if g_contrib decays with g
    g_top = sorted(((g, g_contrib[g], g_abs[g]) for g in g_contrib), key=lambda t: t[0])[:10]
    print("\n=== 6. PTATG IX coprime-gcd g layers (g=1..10) at X = 200,000 ===")
    for g, gs, ga in g_top:
        print(f"  g={g:2d}: signed={gs:+.6f} abs={ga:.5f} ({100*ga/L0:.2f}% of L0)")

    # Fit diagnostic slopes ONLY for scientific reading (NOT used in any proof/bound!)
    xs_big = [r for r in scan_rows if r["X"] >= 10000]
    logX = np.log([r["X"] for r in xs_big])
    alpha_cs = float(np.polyfit(logX, np.log([r["cs_bound"] for r in xs_big]), 1)[0])
    alpha_cs_diag = float(np.polyfit(logX, np.log([r["cs_diag_bound"] for r in xs_big]), 1)[0])
    alpha_cs_inner = float(np.polyfit(logX, np.log([r["cs_inner_times_X"] for r in xs_big]), 1)[0]) - 1.0
    alpha_max_in = float(np.polyfit(logX, np.log([r["max_inner_d_sqrtX"] for r in xs_big]), 1)[0]) - 0.5
    alpha_LD = float(np.polyfit(logX, np.log([r["LD"] for r in xs_big]), 1)[0])
    alpha_L0 = float(np.polyfit(logX, np.log([r["L0"] for r in xs_big]), 1)[0])
    print("\n=== 7. Asymptotic slope diagnostics (X >= 10,000) ===")
    print(f"  L_0:          alpha = {alpha_L0:+.4f}")
    print(f"  L_D:          alpha = {alpha_LD:+.4f}")
    print(f"  CS_diag:      alpha = {alpha_cs_diag:+.4f}  (theory ≈ -0.25 + log)")
    print(f"  CS_actual:    alpha = {alpha_cs:+.4f}  (target for RH: <= -0.5 + eps!)")
    print(f"  inner_energy: alpha = {alpha_cs_inner:+.4f}  (target for RH: <= -1.0 + eps!)")
    print(f"  max_d|in(d)|: alpha = {alpha_max_in:+.4f}  (target for RH: <= -0.5 + eps!)")

    out = {
        "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
        "scope": "Diagnostic analysis of the single open inequality S_X <= C'_eps X^{-1/2+eps}",
        "note": "No proof claimed; zero fitted model parameters. Slopes are descriptive log-log diagnostics only.",
        "scan_rows": scan_rows,
        "prime_steps_X200k": prime_steps,
        "single_prime_X200k": single_prime,
        "shells_y_X200k": shells,
        "p2_slot_patterns_X200k": dict(sorted(slot_patterns.items())),
        "gcd_layers_top10_X200k": [{"g": g, "signed": gs, "abs": ga} for g, gs, ga in g_top],
        "diagnostic_slopes_ge_10k": {
            "L0": alpha_L0,
            "LD": alpha_LD,
            "cs_diag_bound": alpha_cs_diag,
            "cs_actual_bound": alpha_cs,
            "cs_inner_energy": alpha_cs_inner,
            "max_d_inner": alpha_max_in,
        },
    }
    OUT.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {OUT}")


if __name__ == "__main__":
    main()
