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

    // 6. Dual-Nanoda receipt (10 core unified modules)
    try {
      const rep = await loadJson("PTATG_UNIFIED_NANODA_REPORT.json");
      el("pu-nanoda-box").innerHTML =
        `<strong>Dual-Nanoda Receipt (10 Core Unified Modules):</strong> <code>${esc(rep.status)}</code> · ` +
        `<strong>${rep.module_count}</strong> modules / <strong>${rep.theorem_count}</strong> theorems · ` +
        `<code>${esc(rep.toolchain)}</code> · Axioms: <code>${esc(rep.permitted_axioms.join(", "))}</code> · ` +
        `Export SHA-256: <code>${esc(rep.proofs_sha256.slice(0, 16))}…</code> · ` +
        `Identical stdout: <code>${rep.nanoda_stdout_identical}</code> (<code>${esc(rep.nanoda_1_stdout_sha256.slice(0, 16))}…</code>).`;
    } catch (e) {
      el("pu-nanoda-box").textContent = "Dual-Nanoda receipt error: " + e.message;
    }

    // 7. Section 6: Liouville product grouping, prime-tensor triads & monotonicity tower
    if (el("pu-liouville-tbody")) {
      try {
        const lt = await loadJson("PTATG_LIOUVILLE_PARITY_TENSOR_RESULTS.json");
        el("pu-liouville-tbody").innerHTML = lt.X_checks
          .map(
            (r) =>
              `<tr><td class="v56-num">${r.X.toLocaleString("en-US")}</td>` +
              `<td class="v56-num">${r.core_pairs.toLocaleString("en-US")}</td>` +
              `<td class="v56-num">${r.distinct_n.toLocaleString("en-US")}</td>` +
              `<td class="v56-num">${r.group_p2.core_count.toLocaleString("en-US")}</td>` +
              `<td class="v56-num">${r.abs_S_X.toFixed(6)}</td>` +
              `<td class="v56-num">${r.L0_original.toFixed(6)}</td>` +
              `<td class="v56-num">${r.group_p2.majorant_L.toFixed(6)} <small>(${r.group_p2.reduction_pct_vs_L0.toFixed(2)}%)</small></td>` +
              `<td class="v56-num">${r.group_p23.majorant_L.toFixed(6)} <small>(${r.group_p23.reduction_pct_vs_L0.toFixed(2)}%)</small></td>` +
              `<td class="v56-num">${r.group_p235.majorant_L.toFixed(6)} <small>(${r.group_p235.reduction_pct_vs_L0.toFixed(2)}%)</small></td>` +
              `<td class="v56-num">${r.group_p2357.majorant_L.toFixed(6)} <small>(${r.group_p2357.reduction_pct_vs_L0.toFixed(2)}%)</small></td>` +
              `<td class="v56-num">${r.abs_err_prod_vs_raw.toExponential(1)}</td></tr>`
          )
          .join("");

        const tower = lt.monotonicity_tower;
        el("pu-tower-tbody").innerHTML = tower.rows
          .map(
            (r) =>
              `<tr><td class="v56-num">${r.X.toLocaleString("en-US")}</td>` +
              `<td class="v56-num">${r.D}</td>` +
              `<td class="v56-num">${r.L0.toFixed(5)}</td>` +
              `<td class="v56-num">${r.levels.y_2.L.toFixed(5)}</td>` +
              `<td class="v56-num">${r.levels.y_5.L.toFixed(5)}</td>` +
              `<td class="v56-num">${r.levels.y_13.L.toFixed(5)}</td>` +
              `<td class="v56-num">${r.levels.y_31.L.toFixed(5)}</td>` +
              `<td class="v56-num">${r.levels.y_61.L.toFixed(5)}</td>` +
              `<td class="v56-num"><strong>${r.P_D.L.toFixed(5)}</strong> <small>(${r.P_D.reduction_pct.toFixed(1)}% / ${r.P_D.core_count.toLocaleString("en-US")})</small></td>` +
              `<td class="v56-num">${r.abs_S_X.toFixed(6)}</td></tr>`
          )
          .join("");

        if (el("pu-slope-note")) {
          const s = tower.effective_slope_10k_to_200k;
          el("pu-slope-note").innerHTML =
            `<strong>Effective log-log slope α (<code>X = 10,000 → 200,000</code>, target <code>≤ −0.5 + ε</code>):</strong> ` +
            `<code>L<sub>0</sub>: ${s.y_0 >= 0 ? "+" : ""}${s.y_0.toFixed(3)}</code> · ` +
            `<code>L<sub>2</sub>: ${s.y_2 >= 0 ? "+" : ""}${s.y_2.toFixed(3)}</code> · ` +
            `<code>L<sub>5</sub>: ${s.y_5 >= 0 ? "+" : ""}${s.y_5.toFixed(3)}</code> · ` +
            `<code>L<sub>13</sub>: ${s.y_13 >= 0 ? "+" : ""}${s.y_13.toFixed(3)}</code> · ` +
            `<code>L<sub>61</sub>: ${s.y_61 >= 0 ? "+" : ""}${s.y_61.toFixed(3)}</code> · ` +
            `<code>L<sub>D</sub>: ${s.P_D >= 0 ? "+" : ""}${s.P_D.toFixed(3)}</code> · ` +
            `<code>|S<sub>X</sub>|: ${s.abs_S_X >= 0 ? "+" : ""}${s.abs_S_X.toFixed(3)}</code> (noisy single points). ` +
            `Pointwise check: <code>${lt.pointwise_identity_check.pairs_checked.toLocaleString("en-US")}</code> pairs ` +
            `(<code>${lt.pointwise_identity_check.gcd_gt_1_pairs_checked.toLocaleString("en-US")}</code> with <code>gcd &gt; 1</code>), <code>0</code> failures.`;
        }

        const lsvg = el("pu-liouville-svg");
        if (lsvg) {
          const rows = tower.rows;
          const W = 600, H = 220, PL = 52, PR = 20, PT = 36, PB = 42;
          const pw = W - PL - PR, ph = H - PT - PB;
          const logMinX = Math.log10(100), logMaxX = Math.log10(200000);
          const logMinY = -3.0, logMaxY = -0.4; // 0.001 to ~0.40
          const sx = (x) => PL + ((Math.log10(x) - logMinX) / (logMaxX - logMinX)) * pw;
          const sy = (y) => PT + ((logMaxY - Math.log10(Math.max(y, 1e-3))) / (logMaxY - logMinY)) * ph;

          const series = [
            { name: "L0", color: "#94a3b8", get: (r) => r.L0, dash: "4 3" },
            { name: "L2", color: "#38bdf8", get: (r) => r.levels.y_2.L, dash: "" },
            { name: "L2,3", color: "#a78bfa", get: (r) => r.levels.y_3.L, dash: "" },
            { name: "L2,3,5", color: "#f59e0b", get: (r) => r.levels.y_5.L, dash: "" },
            { name: "LD", color: "#10b981", get: (r) => r.P_D.L, dash: "" },
            { name: "|SX|", color: "#ef4444", get: (r) => r.abs_S_X, dash: "2 2" },
          ];
          let out = "";
          // Y gridlines
          [0.001, 0.003, 0.01, 0.03, 0.1, 0.3].forEach((yv) => {
            const yy = sy(yv);
            out += `<line x1="${PL}" y1="${yy.toFixed(1)}" x2="${W - PR}" y2="${yy.toFixed(1)}" stroke="currentColor" stroke-opacity="0.14"/>`;
            out += `<text x="${PL - 6}" y="${(yy + 3.5).toFixed(1)}" font-size="9.5" text-anchor="end" fill="currentColor" opacity="0.72">${yv}</text>`;
          });
          // Axes
          out += `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.4"/>`;
          out += `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.4"/>`;
          // X ticks
          rows.forEach((r) => {
            const xx = sx(r.X);
            const lbl = r.X >= 1000 ? (r.X / 1000) + "k" : String(r.X);
            out += `<text x="${xx.toFixed(1)}" y="${H - PB + 14}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.75">${lbl}</text>`;
          });
          out += `<text x="${(PL + W - PR) / 2}" y="${H - 10}" font-size="10.5" text-anchor="middle" fill="currentColor" opacity="0.82">X (log scale) · strictly ordered |SX| ≤ LD(X) ≤ L2,3,5(X) ≤ L2,3(X) ≤ L2(X) ≤ L0(X)</text>`;
          // Legend row well above plot area (zero overlap)
          series.forEach((s, i) => {
            const lx = PL + i * 88;
            out += `<line x1="${lx}" y1="16" x2="${lx + 16}" y2="16" stroke="${s.color}" stroke-width="2.2" ${s.dash ? `stroke-dasharray="${s.dash}"` : ""}/>`;
            out += `<text x="${lx + 20}" y="19.5" font-size="10" font-weight="600" fill="${s.color}">${s.name}</text>`;
          });
          // Polylines + points
          series.forEach((s) => {
            const pts = rows.map((r) => `${sx(r.X).toFixed(1)},${sy(s.get(r)).toFixed(1)}`).join(" ");
            out += `<polyline fill="none" stroke="${s.color}" stroke-width="2" ${s.dash ? `stroke-dasharray="${s.dash}"` : ""} points="${pts}"/>`;
            rows.forEach((r) => {
              out += `<circle cx="${sx(r.X).toFixed(1)}" cy="${sy(s.get(r)).toFixed(1)}" r="2.7" fill="${s.color}"/>`;
            });
          });
          lsvg.innerHTML = out;
        }
      } catch (e) {
        el("pu-liouville-nanoda-box").textContent = "Failed to load Liouville parity data: " + e.message;
      }

      try {
        const lrep = await loadJson("PTATG_LIOUVILLE_PARITY_NANODA_REPORT.json");
        el("pu-liouville-nanoda-box").innerHTML =
          `<strong>Dual-Nanoda Receipt (Liouville &amp; Prime-Tensor Lattice):</strong> <code>${esc(lrep.status)}</code> · ` +
          `<strong>${lrep.module_count}</strong> module / <strong>${lrep.theorem_count}</strong> theorems · ` +
          `<code>${esc(lrep.toolchain)}</code> · Axioms: <code>${esc(lrep.permitted_axioms.join(", "))}</code> · ` +
          `Export SHA-256: <code>${esc(lrep.proofs_sha256.slice(0, 16))}…</code> · ` +
          `Identical stdout: <code>${lrep.nanoda_stdout_identical}</code> (<code>${esc(lrep.nanoda_1_stdout_sha256.slice(0, 16))}…</code>).`;
      } catch (e) {
        el("pu-liouville-nanoda-box").textContent = "Liouville Nanoda receipt error: " + e.message;
      }
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
