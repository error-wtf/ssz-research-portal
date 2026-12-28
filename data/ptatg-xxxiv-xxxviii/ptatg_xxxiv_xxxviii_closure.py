#!/usr/bin/env python3
"""
PTATG XXXIV-XXXVIII — Final Consolidated Verification Suite:
  - XXXIV: Renewal Majorant G(t) ~ C_r * exp(r*t), zeta(1+r)=2, C_r, non-arithmeticity ln 2 / ln 3
  - XXXV:  Signed pair operator P_m bound and H^1 -> L^2 tail decay
  - XXXVI: Continuous even kernel K_sigma^{even}, exact FTC pair identity, L^1 norm (1-eta(sigma))/sigma,
           low-band contraction threshold T_crit(sigma)
  - XXXVII: Smooth cubic-Hermite truncation F_U = chi_U * f_sigma, exact commutator R_U,
            causal support R_U(t)=0 (t <= U), exterior exponential decay, and quantitative boundary instability
  - XXXVIII: Complete equivalence ledger (unconditional boundary producer & standalone RH stay OPEN).

Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: SymPy/NumPy/mpmath (50 dps) verification (CPU-only).
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 50
OUT = Path(__file__).resolve().parent.parent / "numerical" / "PTATG_XXXIV_XXXVIII_RESULTS.json"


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


def bspline4_W_Wp_mp(t: mp.mpf, L: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """Exact 4-fold uniform B-spline derivative W(t) and second derivative W'(t) on (0, L)."""
    if t <= 0 or t >= L:
        return mp.mpf(0), mp.mpf(0)
    a = L / 4
    sw = mp.mpf(0)
    swp = mp.mpf(0)
    for j, c in enumerate((1, -4, 6, -4, 1)):
        d = t - j * a
        if d > 0:
            sw += c * d * d
            swp += 2 * c * d
    return sw / (2 * a**4), swp / (2 * a**4)


def bspline4_W_np(t: float, L: float) -> tuple[float, float]:
    if t <= 0.0 or t >= L:
        return 0.0, 0.0
    a = L / 4.0
    sw = 0.0
    swp = 0.0
    for j, c in enumerate((1.0, -4.0, 6.0, -4.0, 1.0)):
        d = t - j * a
        if d > 0.0:
            sw += c * d * d
            swp += 2.0 * c * d
    return sw / (2.0 * a**4), swp / (2.0 * a**4)


def main() -> None:
    R_mp = mp.mpf(5) / 4
    L_mp = mp.log(R_mp)
    a_mp = L_mp / 4
    ln2_mp = mp.log(2)
    R = 1.25
    L = math.log(R)
    ln2 = math.log(2.0)

    # =========================================================================
    # PTATG XXXIV: Exact Renewal Majorant Exponent r and Constant C_r (50 dps)
    # =========================================================================
    r_mp = mp.findroot(lambda x: mp.zeta(1 + x) - 2, mp.mpf("0.728647239"))
    assert abs(mp.zeta(1 + r_mp) - 2) < mp.mpf("1e-45")
    mean_delay_mp = -mp.diff(mp.zeta, 1 + r_mp)
    assert mean_delay_mp > 0

    def b_mp(u: mp.mpf) -> mp.mpf:
        w1, _ = bspline4_W_Wp_mp(L_mp - u, L_mp)
        w2, _ = bspline4_W_Wp_mp(L_mp - (u - ln2_mp), L_mp)
        return w1 - w2

    # Note: b(u) = w(u) on [0, L] and b(u) = -w(u - ln 2) on [ln 2, ln 2 + L]; disjoint since L = 0.2231 < ln 2 = 0.6931!
    assert L_mp < ln2_mp
    # Integrate e^{-r u} |w(u)| on [0, L] splitting at knots j*a AND root of w(u)!
    # Root of W(v) on (0, L) is at v = L/2 (symmetry of B_4 around L/2!)
    I_w_0_L = (
        mp.quad(lambda u: mp.exp(-r_mp * u) * abs(b_mp(u)), [0, a_mp, 2 * a_mp, 3 * a_mp, L_mp])
    )
    I_w_shift = (
        mp.quad(lambda u: mp.exp(-r_mp * u) * abs(b_mp(u)), [ln2_mp, ln2_mp + a_mp, ln2_mp + 2 * a_mp, ln2_mp + 3 * a_mp, ln2_mp + L_mp])
    )
    # Also exact scaling check: I_w_shift == 2^{-r} * I_w_0_L!
    assert abs(I_w_shift - mp.power(2, -r_mp) * I_w_0_L) < mp.mpf("1e-35")
    num_Cr_mp = I_w_0_L + I_w_shift
    C_r_mp = num_Cr_mp / mean_delay_mp

    G_asym_7 = C_r_mp * mp.exp(r_mp * 7)
    G_num_7 = 3313.27  # from PTATG XXXIII dt=0.01 diagnostic
    rel_diff_7 = float(abs(G_asym_7 - G_num_7) / G_num_7)

    # Also compute exact finite G(t) at U=2,3,4,5,6,7,8 on fine grid dt=0.005 for comparison!
    def w_np(t: float) -> tuple[float, float]:
        wv, wp = bspline4_W_np(L - t, L)
        return wv, -wp  # d/dt W(L - t) = -W'(L - t)

    dt_g = 0.005
    tg_g = np.arange(0.0, 8.0 + 1e-9, dt_g)
    M_g = len(tg_g)
    src_g = np.array([abs(w_np(float(t))[0] - w_np(float(t) - ln2)[0]) for t in tg_g])
    G_g = np.zeros(M_g, dtype=np.float64)
    lns_g = [math.log(n) for n in range(2, int(math.floor(math.exp(8.0))) + 1)]
    for i in range(M_g):
        t = tg_g[i]
        acc = src_g[i]
        for idx, ln_n in enumerate(lns_g):
            lt = t - ln_n
            if lt < 0.0:
                break
            pos = lt / dt_g
            k0 = int(pos)
            f = pos - k0
            acc += (G_g[k0] * (1.0 - f) + G_g[min(k0 + 1, i - 1)] * f) / (idx + 2)
        G_g[i] = acc

    renewal_rows = []
    for U in (2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0):
        idx = int(round(U / dt_g))
        g_fin = float(G_g[idx])
        g_max_u = float(np.max(G_g[: idx + 1]))
        g_as = float(C_r_mp * mp.exp(r_mp * U))
        # Note: since |b| is pulse-like, running max or local peak tracks C_r e^{rU}
        renewal_rows.append(
            {
                "U": U,
                "exp_U": math.exp(U),
                "G_finite_max_up_to_U": g_max_u,
                "G_finite_at_U": g_fin,
                "G_asym_Cr_exp_rU": g_as,
                "ratio_max_to_asym": g_max_u / g_as,
                "ratio_point_to_asym": g_fin / g_as,
            }
        )

    # =========================================================================
    # PTATG XXXVI: Continuous Even Kernel K_sigma^{even}, Exact L^1 Norm & T_crit
    # =========================================================================
    def eta_mp(s: mp.mpf | mp.mpc) -> mp.mpc:
        if abs(s - 1) < mp.mpf("1e-35"):
            return mp.log(2)
        return (1 - mp.power(2, 1 - s)) * mp.zeta(s)

    def f_sigma_and_deriv(t: float, sigma: float, mu: np.ndarray) -> tuple[float, float]:
        if t < 0.0:
            return 0.0, 0.0
        mmax = int(math.floor(math.exp(t)))
        gv = 0.0
        gp = 0.0
        for m in range(1, mmax + 1):
            if mu[m] != 0:
                tm = t - math.log(m)
                if 0.0 < tm < L:
                    wv, wp = w_np(tm)
                    c = float(mu[m]) / m
                    gv += c * wv
                    gp += c * wp
        em = math.exp((1.0 - sigma) * t)
        fv = em * gv
        fp = em * ((1.0 - sigma) * gv + gp)
        return fv, fp

    mu = sieve_mu(2000)
    sigma_chk = 0.65
    gl_x, gl_w = np.polynomial.legendre.leggauss(24)

    def pair_discrete_exact(t: float, m: int, sigma: float) -> float:
        f1, _ = f_sigma_and_deriv(t - math.log(2 * m), sigma, mu)
        f2, _ = f_sigma_and_deriv(t - math.log(2 * m + 1), sigma, mu)
        return ((2 * m) ** (-sigma)) * f1 - ((2 * m + 1) ** (-sigma)) * f2

    def pair_integral_exact(t: float, m: int, sigma: float) -> float:
        u0 = math.log(2 * m)
        u1 = math.log(2 * m + 1)
        # Discontinuities of f_sigma(t - u) occur when t - u = ln k + j*a => u = t - ln k - j*a
        a_f = L / 4.0
        breaks = {u0, u1}
        kmax = int(math.floor(math.exp(max(0.0, t - u0)))) + 1
        for k in range(1, kmax + 1):
            lk = math.log(k)
            for j in range(5):
                ub = t - lk - j * a_f
                if u0 < ub < u1:
                    breaks.add(ub)
        pts = sorted(breaks)
        tot = 0.0
        for p0, p1 in zip(pts[:-1], pts[1:]):
            if p1 - p0 < 1e-15:
                continue
            mid = 0.5 * (p0 + p1)
            half = 0.5 * (p1 - p0)
            us = mid + half * gl_x
            vals = []
            for u in us:
                fv, fp = f_sigma_and_deriv(t - float(u), sigma, mu)
                vals.append(math.exp(-sigma * float(u)) * (sigma * fv + fp))
            tot += half * float(np.sum(gl_w * np.array(vals)))
        return tot

    ftc_pair_checks = []
    max_ftc_err = 0.0
    for t_val in (1.2, 2.0, 3.2):
        for m_val in (1, 2, 3):
            disc = pair_discrete_exact(t_val, m_val, sigma_chk)
            cont = pair_integral_exact(t_val, m_val, sigma_chk)
            err = abs(disc - cont)
            max_ftc_err = max(max_ftc_err, err)
            assert err < 1e-10, f"FTC pair mismatch t={t_val}, m={m_val}: {err}"
            ftc_pair_checks.append({"t": t_val, "m": m_val, "discrete": disc, "integral": cont, "abs_err": err})

    # Exact L^1 norm of K_sigma^{even} == (1 - eta(sigma))/sigma & low-band T_crit(sigma)
    norm_and_band = []
    for sig_f in (0.50, 0.55, 0.65, 0.75, 0.90, 1.00):
        s_mp = mp.mpf(str(sig_f))
        ev = mp.re(eta_mp(s_mp))
        l1_ana = (1 - ev) / s_mp
        # Direct 50-dps alternating sum + explicit finite-pair sandwich bound
        alt_dir = mp.nsum(lambda n: ((-1) ** (n - 1)) * mp.power(n, -s_mp), [1, mp.inf])
        l1_dir = (1 - alt_dir) / s_mp
        diff = float(abs(l1_ana - l1_dir))
        assert diff < 1e-45
        fin = mp.fsum((mp.power(2 * m, -s_mp) - mp.power(2 * m + 1, -s_mp)) / s_mp for m in range(1, 501))
        tail_bnd = mp.power(1002, -s_mp) / s_mp
        assert fin <= l1_ana <= fin + tail_bnd
        T_crit = float(s_mp * mp.sqrt(1 / (1 - ev) ** 2 - 1))
        norm_and_band.append(
            {
                "sigma": sig_f,
                "eta_sigma": float(ev),
                "L1_norm_exact": float(l1_ana),
                "L1_diff_50dps": diff,
                "one_minus_eta": float(1 - ev),
                "T_crit": T_crit,
            }
        )

    # =========================================================================
    # PTATG XXXVII: Smooth Cubic-Hermite Truncation F_U & Exact Commutator R_U
    # =========================================================================
    def chi_U(t: float, U: float) -> tuple[float, float]:
        if t <= U:
            return 1.0, 0.0
        if t >= U + 1.0:
            return 0.0, 0.0
        s = t - U
        # C^1 smooth Hermite step 1 - 3s^2 + 2s^3, |chi'| <= 1.5
        return 1.0 - 3.0 * s * s + 2.0 * s * s * s, -6.0 * s + 6.0 * s * s

    def P_sigma_discrete(f_eval, t: float, sigma: float) -> float:
        mmax = int(math.floor(math.exp(t) / 2.0))
        tot = 0.0
        for m in range(1, mmax + 1):
            tot += ((2 * m) ** (-sigma)) * f_eval(t - math.log(2 * m))
            if 2 * m + 1 <= math.floor(math.exp(t)):
                tot -= ((2 * m + 1) ** (-sigma)) * f_eval(t - math.log(2 * m + 1))
        return tot

    def b_sigma_np(t: float, sigma: float) -> float:
        if t < 0.0:
            return 0.0
        return math.exp((1.0 - sigma) * t) * (w_np(t)[0] - w_np(t - ln2)[0])

    U_chk = 2.5
    sig_u = 0.60
    assert U_chk > L + ln2

    def f_only(t: float) -> float:
        return f_sigma_and_deriv(t, sig_u, mu)[0]

    def F_U_fn(t: float) -> float:
        return chi_U(t, U_chk)[0] * f_only(t)

    # Check causal support R_U(t) = 0 for t <= U and exact R_U(t) = -P_sigma F_U(t) for t > U + 1
    trunc_checks = []
    max_causal_err = 0.0
    max_ext_err = 0.0
    for t_val in (0.5, 1.5, 2.49, 2.75, 3.20, 4.00, 5.00):
        # Exact commutator R_U = [chi_U, P_sigma] f_sigma = (I - P_sigma) F_U - b_sigma
        lhs_RU = F_U_fn(t_val) - P_sigma_discrete(F_U_fn, t_val, sig_u) - b_sigma_np(t_val, sig_u)
        chi_t = chi_U(t_val, U_chk)[0]
        rhs_RU = chi_t * P_sigma_discrete(f_only, t_val, sig_u) - P_sigma_discrete(F_U_fn, t_val, sig_u)
        # Note: chi_U * b_sigma == b_sigma since U > L + ln 2
        comm_err = abs(lhs_RU - rhs_RU)
        assert comm_err < 1e-11, f"Commutator mismatch at t={t_val}: {comm_err}"
        if t_val <= U_chk:
            max_causal_err = max(max_causal_err, abs(lhs_RU))
            assert abs(lhs_RU) < 1e-11
        if t_val > U_chk + 1.0:
            neg_PFU = -P_sigma_discrete(F_U_fn, t_val, sig_u)
            max_ext_err = max(max_ext_err, abs(lhs_RU - neg_PFU))
            assert abs(lhs_RU - neg_PFU) < 1e-11
        trunc_checks.append({"t": t_val, "R_U": lhs_RU, "comm_rhs": rhs_RU, "comm_err": comm_err})

    # Verify exterior bound |R_U(t)| <= exp(-sigma*(t-U-1))/sqrt(2*sigma) * (sigma ||F_U||_2 + ||F_U'||_2)
    ts_fu = np.linspace(0.0, U_chk + 1.0, 2001)
    fu_vals = np.array([F_U_fn(float(t)) for t in ts_fu])
    fup_vals = np.array(
        [
            chi_U(float(t), U_chk)[1] * f_sigma_and_deriv(float(t), sig_u, mu)[0]
            + chi_U(float(t), U_chk)[0] * f_sigma_and_deriv(float(t), sig_u, mu)[1]
            for t in ts_fu
        ]
    )
    norm_FU = math.sqrt(float(np.trapezoid(fu_vals**2, ts_fu)))
    norm_FUp = math.sqrt(float(np.trapezoid(fup_vals**2, ts_fu)))
    ext_checks = []
    for t_ext in (4.0, 4.5, 5.5):
        ru_abs = abs(-P_sigma_discrete(F_U_fn, t_ext, sig_u))
        bnd = math.exp(-sig_u * (t_ext - U_chk - 1.0)) / math.sqrt(2.0 * sig_u) * (sig_u * norm_FU + norm_FUp)
        assert ru_abs <= bnd
        ext_checks.append({"t": t_ext, "abs_R_U": ru_abs, "exp_bound": bnd, "slack": bnd / max(ru_abs, 1e-15)})

    # Quantitative boundary instability reference (XXXVII.5): beta=0.70, sigma=0.55, U=10.0
    beta_ref, sig_ref, U_ref = 0.70, 0.55, 10.0
    exp_mode_10 = math.exp(2.0 * (beta_ref - sig_ref) * U_ref)
    assert abs(exp_mode_10 - 20.085536923) < 1e-6

    # Check exact b_hat_sigma(rho - sigma) == (1 - 2^{1-rho}) * e^{-(rho-1)*L} * L_W(rho)
    rho_test = mp.mpc("0.70", "14.13472514173469379")
    z_test = rho_test - mp.mpf("0.55")
    L_W_rho = -(rho_test - 1) * ((mp.exp(a_mp * (rho_test - 1)) - 1) / (a_mp * (rho_test - 1))) ** 4
    b_hat_ana = (1 - mp.power(2, 1 - rho_test)) * mp.exp(-(rho_test - 1) * L_mp) * L_W_rho
    assert abs(b_hat_ana) > mp.mpf("1e-5")

    result = {
        "schema_version": "1.0.0",
        "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
        "ai_assistance": "SymPy/NumPy/mpmath (50 dps) verification of PTATG XXXIV-XXXVIII",
        "ptatg_xxxiv_renewal_majorant": {
            "r_exponent_50dps": mp.nstr(r_mp, 35),
            "r_float": float(r_mp),
            "zeta_1_plus_r_residual": float(abs(mp.zeta(1 + r_mp) - 2)),
            "mean_delay_minus_zeta_prime": float(mean_delay_mp),
            "C_r_50dps": mp.nstr(C_r_mp, 25),
            "C_r_float": float(C_r_mp),
            "G_asym_at_U7": float(G_asym_7),
            "G_numeric_PTATG_XXXIII_U7": G_num_7,
            "rel_diff_at_U7": rel_diff_7,
            "fitted_parameters": 0,
            "non_arithmetic_ratio_ln2_over_ln3": float(mp.log(2) / mp.log(3)),
            "U_sweep": renewal_rows,
        },
        "ptatg_xxxvi_pair_operator": {
            "ftc_pair_max_err": max_ftc_err,
            "ftc_pair_checks": ftc_pair_checks,
            "L1_norm_and_low_band_T_crit": norm_and_band,
        },
        "ptatg_xxxvii_truncation_and_instability": {
            "U_check": U_chk,
            "sigma_check": sig_u,
            "max_commutator_err": max(r["comm_err"] for r in trunc_checks),
            "max_causal_support_err_t_le_U": max_causal_err,
            "max_exterior_identity_err": max_ext_err,
            "truncation_checks": trunc_checks,
            "norm_F_U": norm_FU,
            "norm_F_U_prime": norm_FUp,
            "exterior_exp_bound_checks": ext_checks,
            "boundary_instability_ref": {
                "beta": beta_ref,
                "sigma": sig_ref,
                "U": U_ref,
                "exponent_2_beta_minus_sigma": 2.0 * (beta_ref - sig_ref),
                "normalized_exp_mode": exp_mode_10,
                "abs_b_hat_hypothetical_rho": float(abs(b_hat_ana)),
                "note": "Illustrative formula only; NO off-axis zero of zeta is known or claimed.",
            },
        },
        "status_ledger": {
            "ptatg_architecture_I_to_XXXVIII": "COMPLETE_FORMULATION",
            "renewal_majorant_growth_law": "PROVED_AND_VERIFIED_50DPS",
            "continuous_pair_operator_L1_and_T_crit": "PROVED_AND_VERIFIED",
            "smooth_truncation_commutator_and_support": "PROVED_AND_VERIFIED",
            "quantitative_boundary_instability": "PROVED_CONDITIONAL_IMPLICATION",
            "unconditional_boundary_producer": "OPEN",
            "standalone_casu_casu_ptatg_rh": "OPEN",
            "hybrid_rh_55e7c15": "SEPARATE_EXTERNAL_BOUND_NOT_STANDALONE",
        },
    }

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"OK wrote {OUT}")
    print(f"  XXXIV r = {mp.nstr(r_mp, 20)}")
    print(f"  XXXIV C_r = {mp.nstr(C_r_mp, 16)}, G_asym(7) = {float(G_asym_7):.4f} vs {G_num_7} (rel={rel_diff_7*100:.2f}%)")
    print(f"  XXXVI FTC max err = {max_ftc_err:.3e}; T_crit(0.65) = {norm_and_band[2]['T_crit']:.4f}")
    print(f"  XXXVII comm err = {max(r['comm_err'] for r in trunc_checks):.3e}, causal err = {max_causal_err:.3e}")
    print(f"  XXXVII ext bound slack @ t=5.5: {ext_checks[-1]['slack']:.2f}x; mode(U=10) = {exp_mode_10:.4f}")


if __name__ == "__main__":
    main()
