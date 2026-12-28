/* PTATG XI-XXXII & SSZ Relational Memory Bridge interactive data-driven renderers.
 * Loads verified JSON directly from data/ptatg-xi-xxxii/ (zero fabricated data).
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const BASE = "data/ptatg-xi-xxxii/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const loadJson = async (name) => {
    const r = await fetch(BASE + name, { cache: "no-store" });
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.json();
  };

  async function init() {
    if (!el("px-kernel-svg")) return;
    let d;
    try {
      d = await loadJson("PTATG_XI_XXXII_RESULTS.json");
    } catch (e) {
      el("px-kernel-note").textContent = "Error loading PTATG_XI_XXXII_RESULTS.json: " + e.message;
      return;
    }

    // 1. Causal Eta convolution kernel k(t) = e^{-t} 1_{floor(e^t) odd}
    const kProf = d.ptatg_xxxi_xxxii.causal_kernel_profile;
    const kSvg = el("px-kernel-svg");
    {
      const W = 560, H = 220, PL = 46, PR = 20, PT = 18, PB = 34;
      const xOf = (t) => PL + (t / 3.0) * (W - PL - PR);
      const yOf = (y) => PT + (1 - y / 1.08) * (H - PT - PB);
      const envPts = kProf.map((p) => `${xOf(p.t).toFixed(1)},${yOf(p.env).toFixed(1)}`).join(" ");
      const kPts = kProf.map((p) => `${xOf(p.t).toFixed(1)},${yOf(p.k).toFixed(1)}`).join(" ");
      let ticks = "";
      for (let t = 0; t <= 3; t += 0.5) {
        ticks += `<text x="${xOf(t).toFixed(1)}" y="${H - PB + 14}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.75">${t.toFixed(1)}</text>`;
      }
      for (let y = 0; y <= 1.01; y += 0.25) {
        ticks += `<text x="${PL - 6}" y="${(yOf(y) + 3).toFixed(1)}" font-size="10" text-anchor="end" fill="currentColor" opacity="0.75">${y.toFixed(2)}</text>`;
      }
      kSvg.innerHTML =
        `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
        `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
        ticks +
        `<polyline fill="none" stroke="currentColor" stroke-opacity="0.55" stroke-dasharray="5,4" stroke-width="1.6" points="${envPts}"/>` +
        `<polyline fill="none" stroke="#38bdf8" stroke-width="2" points="${kPts}"/>` +
        `<text x="${W - PR - 190}" y="${PT + 16}" font-size="11" fill="#38bdf8">k(t) = e⁻ᵗ · 1_{⌊eᵗ⌋ odd}</text>` +
        `<text x="${W - PR - 190}" y="${PT + 32}" font-size="11" fill="currentColor" opacity="0.75">Envelope e⁻ᵗ</text>` +
        `<text x="${W / 2}" y="${H - 6}" font-size="11" text-anchor="middle" fill="currentColor" opacity="0.85">Logarithmic scale t = ln(n)</text>`;
    }

    // 2. Global Euler divergence (XI.5) table
    const edTb = el("px-euler-tbody");
    if (edTb) {
      edTb.innerHTML = d.ptatg_xi.global_euler_divergence_sigma_0_6
        .map(
          (r) =>
            `<tr><td class="v56-num">${r.y.toLocaleString()}</td><td class="v56-num">${r.asymptotic_scale_y_pow_1msig_over_lny.toFixed(3)}</td><td class="v56-num">+${r.max_log_abs_Q_y.toFixed(3)}</td><td class="v56-num">+${r.log_I_euler_interval_1_2.toFixed(3)}</td><td class="v56-num">${r.I_arith_cutoff_interval_1_2.toFixed(3)}</td></tr>`
        )
        .join("");
    }

    // 3. Infinite Euler-B-spline vs L_4 SVG (XXIV-XXV)
    const bsSvg = el("px-bspline-svg");
    const bsRows = d.ptatg_xxiv_xxvi.infinite_bspline_bounds_sigma_0_65;
    if (bsSvg) {
      const W = 560, H = 220, PL = 54, PR = 20, PT = 18, PB = 34;
      const xOf = (t) => PL + (Math.log10(t) - 1) / (Math.log10(2000) - 1) * (W - PL - PR);
      const yOf = (v) => PT + (1 - (Math.log10(v) + 11) / 13) * (H - PT - PB);
      const pInf = bsRows.map((r) => `${xOf(r.t).toFixed(1)},${yOf(Math.max(r.abs_L_inf, 1e-11)).toFixed(1)}`).join(" ");
      const pL4 = bsRows.map((r) => `${xOf(r.t).toFixed(1)},${yOf(Math.max(r.abs_L4_for_comparison, 1e-11)).toFixed(1)}`).join(" ");
      const pBnd = bsRows.map((r) => `${xOf(r.t).toFixed(1)},${yOf(Math.min(Math.max(r.bound_2_1pt_exp_mcL_sqrt_t, 1e-11), 100)).toFixed(1)}`).join(" ");
      let ticks = "";
      for (const tv of [10, 50, 200, 600, 2000]) {
        ticks += `<text x="${xOf(tv).toFixed(1)}" y="${H - PB + 14}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.75">${tv}</text>`;
      }
      for (const lv of [0, -3, -6, -9]) {
        ticks += `<text x="${PL - 6}" y="${(yOf(Math.pow(10, lv)) + 3).toFixed(1)}" font-size="10" text-anchor="end" fill="currentColor" opacity="0.75">10^${lv}</text>`;
      }
      bsSvg.innerHTML =
        `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
        `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
        ticks +
        `<polyline fill="none" stroke="#f59e0b" stroke-dasharray="4,4" stroke-width="1.8" points="${pBnd}"/>` +
        `<polyline fill="none" stroke="#ef4444" stroke-width="2.2" points="${pL4}"/>` +
        `<polyline fill="none" stroke="#22c55e" stroke-width="2.4" points="${pInf}"/>` +
        `<text x="${PL + 12}" y="${H - PB - 46}" font-size="11" fill="#22c55e">|L_∞(0.65+it)|</text>` +
        `<text x="${PL + 12}" y="${H - PB - 30}" font-size="11" fill="#ef4444">|L_4(0.65+it)|</text>` +
        `<text x="${PL + 12}" y="${H - PB - 14}" font-size="11" fill="#f59e0b">Upper bound 2(1+t)exp(−c_L√t)</text>` +
        `<text x="${W / 2}" y="${H - 6}" font-size="11" text-anchor="middle" fill="currentColor" opacity="0.85">Frequency t (log scale)</text>`;
    }

    // 4. Positive-coefficient obstruction table (XXI)
    const posTb = el("px-pos-tbody");
    if (posTb) {
      posTb.innerHTML = d.ptatg_xix_xx_xxi.positive_coefficient_obstruction_sigma_0_65
        .map(
          (r) =>
            `<tr><td class="v56-num">${r.N.toLocaleString()}</td><td class="v56-num">${r.E_low_neg.toFixed(3)}</td><td class="v56-num">${r.E_low_pos.toFixed(3)}</td><td class="v56-num">${r.E_low_pos_over_N_pow_2m2sig.toFixed(4)}</td><td class="v56-num"><strong>${r.ratio_pos_to_neg.toFixed(1)}×</strong></td></tr>`
        )
        .join("");
    }

    // 5. Interactive Off-Axis Zero Energy Lower Bound explorer (XXXII)
    const bSl = el("px-beta-slider");
    const sSl = el("px-sigma-slider");
    const out = el("px-offaxis-out");
    const nSl = el("px-logN-slider");
    const renderOffAxis = () => {
      if (!bSl || !sSl || !out || !nSl) return;
      const beta = parseFloat(bSl.value);
      const sigma = Math.min(parseFloat(sSl.value), beta - 0.01);
      const logN = parseFloat(nSl.value);
      if (el("px-beta-val")) el("px-beta-val").textContent = beta.toFixed(3);
      if (el("px-sigma-val")) el("px-sigma-val").textContent = sigma.toFixed(3);
      if (el("px-logN-val")) el("px-logN-val").textContent = "10^" + logN.toFixed(1);
      const expnt = 2 * (beta - sigma);
      const factor = Math.pow(10, logN * expnt);
      const pre = 0.5 * beta * beta * sigma;
      out.innerHTML = `Hypothetical off-axis zero (illustrative formula only; <strong>none is known</strong>): forced exponent <code>2(β−σ) = ${expnt.toFixed(4)}</code>, normalized growth <code>N<sup>2(β−σ)</sup> = ${factor.toExponential(3)}</code> at <code>N = 10<sup>${logN.toFixed(1)}</sup></code>, algebraic prefactor <code>β²σ/2 = ${pre.toFixed(4)}</code> (multiplied by <code>|ĥ(z_ρ)|² &gt; 0</code>).`;
    };
    if (bSl && sSl && nSl) {
      bSl.addEventListener("input", renderOffAxis);
      sSl.addEventListener("input", renderOffAxis);
      nSl.addEventListener("input", renderOffAxis);
      renderOffAxis();
    }

    // 6. SSZ Relational Memory compression table
    const sszTb = el("px-ssz-tbody");
    if (sszTb) {
      sszTb.innerHTML = d.ssz_relational_memory_bridge.rows
        .map(
          (r) =>
            `<tr><td class="v56-num">${r.n.toLocaleString()}</td><td class="v56-num">${r.t_n.toFixed(5)}</td><td class="v56-num">${r.delta_t_n.toFixed(7)}</td><td class="v56-num">${r.envelope_exp_minus_tn.toFixed(7)}</td><td class="v56-num">${r.ratio_dt_to_env.toFixed(7)}</td><td class="v56-num">${r.golden_step_ln_phi.toFixed(7)}</td></tr>`
        )
        .join("");
    }

    // 7. Nanoda receipt hydration
    const nr = el("px-nanoda-box");
    if (nr) {
      try {
        const rep = await loadJson("PTATG_XI_XXXII_NANODA_REPORT.json");
        nr.innerHTML = `<strong>Dual-Nanoda Receipt:</strong> <code>${esc(rep.status)}</code> · <strong>${rep.module_count}</strong> modules / <strong>${rep.theorem_count}</strong> theorems · <code>${esc(rep.toolchain)}</code> · Axioms: <code>${esc(rep.permitted_axioms.join(", "))}</code> · Export SHA-256: <code>${esc(rep.proofs_sha256.slice(0, 16))}…</code> · Identical stdout: <code>${rep.nanoda_stdout_identical}</code> (<code>${esc(rep.nanoda_1_stdout_sha256.slice(0, 16))}…</code>).`;
      } catch (e) {
        nr.textContent = "Dual-Nanoda receipt loading failed: " + e.message;
      }
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
