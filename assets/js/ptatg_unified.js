/* Unified A11-DIRECT x B1-B14 x PTATG I-XXXVIII interactive data-driven renderer.
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const BASE = "data/ptatg-unified/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const loadJson = async (name) => {
    const r = await fetch(BASE + name, { cache: "no-store" });
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.json();
  };

  async function init() {
    if (!el("pu-vaughan-tbody")) return;
    let d;
    try {
      d = await loadJson("PTATG_UNIFIED_RESULTS.json");
    } catch (e) {
      el("pu-nanoda-box").textContent = "Failed to load PTATG_UNIFIED_RESULTS.json: " + e.message;
      return;
    }

    // 1. Vaughan exact bridge table
    el("pu-vaughan-tbody").innerHTML = d.part_a_a11_vaughan_bridge.vaughan_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.X}</td><td class="v56-num">${r.H}</td><td class="v56-num">${r.D_eq_Q}</td>` +
          `<td class="v56-num">${r.T_star_direct.toFixed(6)}</td><td class="v56-num">${r.abs_err.toExponential(2)}</td>` +
          `<td class="v56-num">${r.short_sum.toFixed(5)}</td><td class="v56-num">${r.rat_sum.toFixed(5)}</td>` +
          `<td class="v56-num">${r.core_sum.toFixed(5)}</td><td class="v56-num"><strong>${r.rem_abs.toFixed(5)}</strong> ≤ ${r.rem_bound_12sqrtC.toFixed(3)}</td>` +
          `<td class="v56-num">${r.n_core_sqf}</td></tr>`
      )
      .join("");

    // 2. B13 <-> A11 (1,2,3,4,3,2,1) reconstruction table
    el("pu-recon-tbody").innerHTML = d.part_b_bspline_two_box_reconstruction.reconstruction_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.X}</td><td class="v56-num">${r.T_star_direct.toFixed(8)}</td>` +
          `<td class="v56-num">${r.T_star_reconstructed.toFixed(8)}</td><td class="v56-num">${r.abs_err.toExponential(2)}</td></tr>`
      )
      .join("");

    // 3. Mertens convolution + explicit boundary bound tables
    el("pu-mertens-tbody").innerHTML = d.part_c_mertens_conv_and_boundary.mertens_convolution_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.t.toFixed(1)}</td><td class="v56-num">${r.g_direct.toFixed(8)}</td>` +
          `<td class="v56-num">${r.g_mertens_conv.toFixed(8)}</td><td class="v56-num">${r.abs_err.toExponential(2)}</td></tr>`
      )
      .join("");

    el("pu-boundary-tbody").innerHTML = d.part_c_mertens_conv_and_boundary.explicit_boundary_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.sigma.toFixed(2)}</td><td class="v56-num">${r.U.toFixed(1)}</td>` +
          `<td class="v56-num">${r.C_sigma_w_chi.toFixed(2)}</td><td class="v56-num">${r.mertens_int_0_U1.toFixed(4)}</td>` +
          `<td class="v56-num">${r.norm_R_U_discrete_L2.toFixed(4)}</td><td class="v56-num">${r.rhs_mertens_bound.toFixed(2)}</td>` +
          `<td class="v56-num"><strong>${r.bound_ratio_rhs_over_R.toFixed(1)}×</strong></td></tr>`
      )
      .join("");

    // 4. Parity compensation +1 gain table & clean SVG bar chart
    const par = d.part_e_parity_compensation.parity_ibp_checks;
    el("pu-parity-tbody").innerHTML = par
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.t.toFixed(1)}</td><td class="v56-num">${r.R_U_cont_even.toFixed(6)}</td>` +
          `<td class="v56-num">${r.diff_orig_vs_p.toExponential(2)}</td><td class="v56-num">${r.diff_orig_vs_ibp.toExponential(2)}</td>` +
          `<td class="v56-num">${r.bound_k1.toFixed(2)}</td><td class="v56-num"><strong>${r.exp_gain_factor.toFixed(2)}×</strong></td></tr>`
      )
      .join("");

    const svg = el("pu-gap-svg");
    if (svg) {
      // Exponent-gap SVG comparing 1-sigma (0.450), beta-sigma (0.150), and target producer (0.000)
      const bars = [
        { label: "Uncond. upper (1 − σ)", val: 0.45, color: "#f59e0b" },
        { label: "Hyp. lower (β − σ)", val: 0.15, color: "#ef4444" },
        { label: "Target producer (δ → 0)", val: 0.012, color: "#10b981", display: "0.000" },
      ];
      const W = 560, H = 138, PL = 185, PR = 65, rowH = 30;
      const maxV = 0.5;
      let inner = `<line x1="${PL}" y1="16" x2="${PL}" y2="${16 + bars.length * rowH + 6}" stroke="currentColor" stroke-opacity="0.35"/>`;
      bars.forEach((b, i) => {
        const y = 24 + i * rowH;
        const bw = (b.val / maxV) * (W - PL - PR);
        inner +=
          `<text x="${PL - 10}" y="${y + 13}" font-size="11" text-anchor="end" fill="currentColor" opacity="0.9">${b.label}</text>` +
          `<rect x="${PL}" y="${y}" width="${bw.toFixed(1)}" height="18" rx="4" fill="${b.color}" fill-opacity="0.88"/>` +
          `<text x="${(PL + bw + 8).toFixed(1)}" y="${y + 13}" font-size="11" font-weight="600" fill="${b.color}">${b.display || b.val.toFixed(3)}</text>`;
      });
      inner += `<text x="${(PL + W - PR) / 2}" y="${H - 8}" font-size="10.5" text-anchor="middle" fill="currentColor" opacity="0.78">Exponent in e^(α U) at illustrative β = 0.70, σ = 0.55 (no off-axis zero claimed)</text>`;
      svg.innerHTML = inner;
    }

    // 5. Source nonvanishing KPI fill
    const sf = d.part_f_source_nonvanishing;
    if (el("pu-source-box")) {
      el("pu-source-box").innerHTML =
        `<strong>Illustrative 50-dps source check</strong> (hypothetical <code>ρ = 0.70 + 14.1347i</code>, NO off-axis zero known or claimed): ` +
        `<code>|1 − 2<sup>1−ρ</sup>| = ${sf.abs_1_minus_2_pow_1_minus_rho.toFixed(6)}</code> · ` +
        `<code>|e<sup>−(ρ−1)L</sup>| = ${sf.abs_exp_factor.toFixed(6)}</code> · ` +
        `<code>|L<sub>W</sub>(ρ)| = ${sf.abs_L_W_rho.toFixed(6)}</code> · ` +
        `<code>|b̂<sub>σ</sub>(ρ−σ)| = ${sf.abs_b_hat_sigma.toFixed(6)} &gt; 0</code>.`;
    }

    // 6. Dual-Nanoda receipt
    try {
      const rep = await loadJson("PTATG_UNIFIED_NANODA_REPORT.json");
      el("pu-nanoda-box").innerHTML =
        `<strong>Dual-Nanoda Receipt:</strong> <code>${esc(rep.status)}</code> · ` +
        `<strong>${rep.module_count}</strong> modules / <strong>${rep.theorem_count}</strong> theorems · ` +
        `<code>${esc(rep.toolchain)}</code> · Axioms: <code>${esc(rep.permitted_axioms.join(", "))}</code> · ` +
        `Export SHA-256: <code>${esc(rep.proofs_sha256.slice(0, 16))}…</code> · ` +
        `Identical stdout: <code>${rep.nanoda_stdout_identical}</code> (<code>${esc(rep.nanoda_1_stdout_sha256.slice(0, 16))}…</code>).`;
    } catch (e) {
      el("pu-nanoda-box").textContent = "Dual-Nanoda receipt error: " + e.message;
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
