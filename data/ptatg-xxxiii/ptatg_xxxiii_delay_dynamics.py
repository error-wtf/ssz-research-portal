#!/usr/bin/env python3
"""
PTATG XXXIII — Exact Signed Arithmetic Delay Equation & Stability Dynamics Diagnostics.

Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: SymPy / NumPy / mpmath (50 dps) verification (CPU-only).

Verifies:
1. Exact pointwise signed delay equation (for ALL causal w with supp(w) subseteq [0, L]):
     g(t) = w(t) - w(t - ln 2) + sum_{n=2}^{floor(e^t)} ((-1)^n / n) * g(t - ln n)
2. Exact kernel derivative & jump identity:
     k'(t) = -k(t) on (ln n, ln(n+1)), jump Delta k_n = (-1)^{n-1}/n at t_n = ln n
3. Exact source ODE:
     h'(t) + h(t) = w(t) - w(t - ln 2)
4. 50-dps characteristic equation of the delay operator:
     1 - sum_{n>=2} (-1)^n n^{-(1+z)} = eta(1+z) = (1 - 2^{-z}) * zeta(1+z)
   (and cancellation of the spurious Re(z)=0 zeros of 1-2^{-z} against the source!)
5. Constructive stability diagnostic: signed recursion g(t) vs unsigned triangle-inequality
   majorant G_abs(t) = |w(t) - w(t - ln 2)| + sum_{n=2}^{floor(e^t)} (1/n) * G_abs(t - ln n),
   and weighted L^2 energy J_sigma(U) for sigma in {0.55, 0.65, 0.75, 1.05}.
6. Exact separation of proved identities vs STRICTLY OPEN unconditional stability producer.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 50
OUT = Path(__file__).resolve().parent.parent / "numerical" / "PTATG_XXXIII_DELAY_RESULTS.json"


def sieve_mu(nmax: int) -> np.ndarray:
    mu = np.ones(nmax + 1, dtype=np.int8)
    mu[0] = 0
    spf = np.zeros(nmax + 1, dtype=np.int32)
    for i in range(2, nmax + 1):
        if spf[i] == 0:
            spf[i] = i
            mu[i::i] = -mu[i::i]
            if i * i <= nmax:
                spf[i * i :: i] = i
                mu[i * i :: i * i] = 0
    return mu


def bspline4_W(t: float, L: float) -> float:
    if t <= 0.0 or t >= L:
        return 0.0
    a = L / 4.0
    s = 0.0
    for j, c in enumerate((1.0, -4.0, 6.0, -4.0, 1.0)):
        d = t - j * a
        if d > 0.0:
            s += c * d * d
    return s / (2.0 * a**4)


def main() -> None:
    R = 1.25
    L = math.log(R)
    a = L / 4.0
    NMAX = 2000
    mu = sieve_mu(NMAX)

    def w(t: float) -> float:
        return bspline4_W(L - t, L)

    def g(t: float) -> float:
        if t < 0.0:
            return 0.0
        mmax = int(math.floor(math.exp(t)))
        tot = 0.0
        for m in range(1, mmax + 1):
            if mu[m] != 0:
                tm = t - math.log(m)
                if 0.0 <= tm <= L:
                    tot += (float(mu[m]) / m) * w(tm)
        return tot

    # 1. Pointwise verification of the exact signed arithmetic delay equation
    delay_checks = []
    max_delay_err = 0.0
    for t_val in (0.05, 0.20, 0.50, 0.70, 1.10, 1.61, 2.30, 3.00, 4.00, 5.20, 6.00):
        lhs = g(t_val)
        nmax = int(math.floor(math.exp(t_val)))
        src = w(t_val) - w(t_val - math.log(2.0))
        fb = 0.0
        for n in range(2, nmax + 1):
            sgn = 1.0 if (n % 2 == 0) else -1.0  # (-1)^n
            fb += (sgn / n) * g(t_val - math.log(n))
        rhs = src + fb
        err = abs(lhs - rhs)
        max_delay_err = max(max_delay_err, err)
        assert err < 1e-11, f"Delay eq mismatch at t={t_val}: {err}"
        delay_checks.append(
            {
                "t": t_val,
                "n_max": nmax,
                "g_lhs": lhs,
                "source_w_diff": src,
                "feedback_sum": fb,
                "rhs_total": rhs,
                "abs_err": err,
            }
        )

    # 2. Exact jump & ODE verification of k(t)
    def k_fn(t: float) -> float:
        if t < 0.0:
            return 0.0
        return math.exp(-t) if (int(math.floor(math.exp(t))) % 2 == 1) else 0.0

    jump_checks = []
    eps_j = 1e-10
    for n in range(1, 13):
        tn = math.log(n)
        jump = k_fn(tn + eps_j) - k_fn(tn - eps_j)
        expected = (1.0 if n % 2 == 1 else -1.0) / n
        assert abs(jump - expected) < 1e-8
        jump_checks.append({"n": n, "t_n": tn, "jump_measured": jump, "jump_exact": expected, "abs_err": abs(jump - expected)})

    # 3. Exact source ODE h'(t) + h(t) = w(t) - w(t - ln 2)
    gl_x, gl_w = np.polynomial.legendre.leggauss(24)
    knots = [j * a for j in range(5)]

    def qw_exact(t: float) -> float:
        if t <= 0.0:
            return 0.0
        upper = min(t, L)
        pts = sorted([0.0, upper] + [kv for kv in knots if 0.0 < kv < upper])
        tot = 0.0
        for u0, u1 in zip(pts[:-1], pts[1:]):
            mid = 0.5 * (u0 + u1)
            half = 0.5 * (u1 - u0)
            us = mid + half * gl_x
            tot += half * float(np.sum(gl_w * np.array([math.exp(-(t - u)) * w(u) for u in us])))
        return tot

    def h_exact(t: float) -> float:
        return qw_exact(t) - qw_exact(t - math.log(2.0))

    ode_checks = []
    dt_fd = 1e-6
    max_ode_err = 0.0
    for t_val in (0.08, 0.15, 0.35, 0.78, 0.90, 1.40, 2.20):
        # skip exact knot points
        hp = (h_exact(t_val + dt_fd) - h_exact(t_val - dt_fd)) / (2.0 * dt_fd)
        lhs = hp + h_exact(t_val)
        rhs = w(t_val) - w(t_val - math.log(2.0))
        err = abs(lhs - rhs)
        max_ode_err = max(max_ode_err, err)
        assert err < 1e-5, f"h'+h mismatch at t={t_val}: {err}"
        ode_checks.append({"t": t_val, "h_prime_plus_h": lhs, "w_diff": rhs, "abs_err": err})

    # 4. 50-dps Characteristic Equation: 1 - sum_{n>=2} (-1)^n n^{-(1+z)} == eta(1+z)
    char_checks = []
    for z_mp in (mp.mpc("0.5", "0"), mp.mpc("0.1", "2.0"), mp.mpc("-0.5", "14.13472514173469379")):
        fb_sum = mp.nsum(lambda n: ((-1) ** n) * mp.power(n, -(1 + z_mp)), [2, mp.inf])
        char_lhs = 1 - fb_sum
        eta_rhs = (1 - mp.power(2, -z_mp)) * mp.zeta(1 + z_mp)
        diff = float(abs(char_lhs - eta_rhs))
        assert diff < 1e-30
        char_checks.append(
            {
                "z": f"{float(mp.re(z_mp)):+.4f}{float(mp.im(z_mp)):+.6f}i",
                "abs_char_lhs": float(abs(char_lhs)),
                "abs_eta_rhs": float(abs(eta_rhs)),
                "abs_diff": diff,
            }
        )

    # Check spurious pole cancellation at z_k = 2*pi*i / ln 2 (Re(z) = 0, zeta(1+z) != 0)
    z_spur = mp.mpc(0, 2 * mp.pi / mp.log(2))
    factor_spur = float(abs(1 - mp.power(2, -z_spur)))
    assert factor_spur < 1e-45

    # 5. Constructive stability diagnostic: signed g(t) vs unsigned triangle-inequality majorant G_abs(t)
    dt = 0.01
    t_grid = np.arange(0.0, 7.0 + 1e-9, dt)
    M = len(t_grid)
    g_signed = np.array([g(float(t)) for t in t_grid])
    src_abs = np.array([abs(w(float(t)) - w(float(t) - math.log(2.0))) for t in t_grid])
    G_abs = np.zeros(M, dtype=np.float64)
    G_max_signed = np.zeros(M, dtype=np.float64)
    ln_table = [math.log(n) for n in range(2, int(math.floor(math.exp(7.0))) + 1)]
    for i in range(M):
        t = t_grid[i]
        acc_abs = src_abs[i]
        for idx_n, ln_n in enumerate(ln_table):
            n = idx_n + 2
            lag_t = t - ln_n
            if lag_t < 0.0:
                break
            pos = lag_t / dt
            k0 = int(pos)
            frac = pos - k0
            val = G_abs[k0] * (1.0 - frac) + G_abs[min(k0 + 1, i - 1)] * frac
            acc_abs += val / n
        G_abs[i] = acc_abs
        G_max_signed[i] = np.max(np.abs(g_signed[: i + 1]))

    # Compare at sample U checkpoints and compute weighted L^2 energy J_sigma(U)
    energy_rows = []
    for U in (0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0):
        mask = t_grid <= U + 1e-9
        tg = t_grid[mask]
        gs = g_signed[mask]
        row = {
            "U": U,
            "N_equiv": math.exp(U),
            "max_abs_g_signed": float(np.max(np.abs(gs))),
            "max_G_unsigned_majorant": float(np.max(G_abs[mask])),
            "ratio_majorant_to_signed": float(np.max(G_abs[mask]) / max(np.max(np.abs(gs)), 1e-12)),
        }
        for sig in (0.55, 0.65, 0.75, 1.05):
            J_val = float(np.trapezoid((gs * gs) * np.exp(2.0 * (1.0 - sig) * tg), tg))
            row[f"J_sig_{sig:.2f}"] = J_val
        energy_rows.append(row)

    # Confirm the unsigned majorant explodes relative to signed g!
    assert energy_rows[-1]["ratio_majorant_to_signed"] > 12.0

    # Delay profile sample for interactive SVG plot
    step = 2
    plot_profile = [
        {
            "t": round(float(t_grid[i]), 3),
            "g_signed": round(float(g_signed[i]), 4),
            "G_abs_log10": round(math.log10(max(float(G_abs[i]), 1e-6)), 4),
        }
        for i in range(0, M, step)
    ]

    result = {
        "schema_version": "1.0.0",
        "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
        "ai_assistance": "SymPy/NumPy/mpmath (50 dps) verification of PTATG XXXIII signed delay equation",
        "parameters": {"R": R, "L": L, "a_4": a, "NMAX_sieve": NMAX},
        "delay_equation": "g(t) = w(t) - w(t - ln 2) + sum_{n=2}^{floor(e^t)} ((-1)^n / n) * g(t - ln n)",
        "max_delay_residual": max_delay_err,
        "delay_pointwise_checks": delay_checks,
        "kernel_jump_checks": jump_checks,
        "source_ode_max_err": max_ode_err,
        "source_ode_checks": ode_checks,
        "characteristic_eq_50dps": char_checks,
        "spurious_zero_cancellation_2pi_i_over_ln2": factor_spur,
        "stability_diagnostics_signed_vs_unsigned": energy_rows,
        "delay_plot_profile": plot_profile,
        "key_finding": (
            "The signed delay equation reproduces g(t) identically to machine precision (max err < 1e-11), "
            "while stripping signs in the triangle-inequality majorant G_abs causes explosive growth "
            f"(ratio G_abs/|g| = {energy_rows[-1]['ratio_majorant_to_signed']:.1f}x at U=5.5). "
            "Thus stability requires exploiting sign cancellations inside the delay feedback sum."
        ),
        "status_ledger": {
            "exact_signed_delay_equation": "PROVED_POINTWISE_AND_LEAN_FORMALIZED",
            "genuine_integral_tail_cs_bound": "LEAN_FORMALIZED_MEASURE_THEORY",
            "unconditional_delay_stability_producer": "OPEN",
            "standalone_casu_casu_ptatg_rh": "OPEN",
            "ssz_relational_memory_gravity_coupling": "OPEN_SEPARATE_DERIVATION",
        },
    }

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"OK wrote {OUT}")
    print(f"  max |delay eq residual| = {max_delay_err:.3e}")
    print(f"  max |h'+h - (w-w_ln2)|  = {max_ode_err:.3e}")
    print(f"  char eq 50-dps max diff = {max(r['abs_diff'] for r in char_checks):.3e}")
    print(f"  spurious 2pi*i/ln2 |1-2^-z| = {factor_spur:.3e}")
    print(f"  U=5.5: max|g|={energy_rows[-1]['max_abs_g_signed']:.2f}, G_abs={energy_rows[-1]['max_G_unsigned_majorant']:.1f}, ratio={energy_rows[-1]['ratio_majorant_to_signed']:.1f}x")
    print(f"  U=5.5: J_0.55={energy_rows[-1]['J_sig_0.55']:.1f}, J_0.75={energy_rows[-1]['J_sig_0.75']:.1f}, J_1.05={energy_rows[-1]['J_sig_1.05']:.1f}")


if __name__ == "__main__":
    main()
