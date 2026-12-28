/* PTATG XXXIV-XXXVIII interactive data-driven renderer (completes PTATG I-XXXVIII formulation).
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const BASE = "data/ptatg-xxxiv-xxxviii/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const loadJson = async (name) => {
    const r = await fetch(BASE + name, { cache: "no-store" });
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.json();
  };

  function updateInstabilityLab(refData) {
    const bEl = el("pxf-beta");
    const sEl = el("pxf-sigma");
    const uEl = el("pxf-U");
    const out = el("pxf-lab-out");
    if (!bEl || !sEl || !uEl || !out) return;
    const render = () => {
      const beta = parseFloat(bEl.value);
      const sigma = parseFloat(sEl.value);
      const U = parseFloat(uEl.value);
      el("pxf-beta-val").textContent = beta.toFixed(2);
      el("pxf-sigma-val").textContent = sigma.toFixed(2);
      el("pxf-U-val").textContent = U.toFixed(1);
      if (beta <= sigma) {
        out.innerHTML = `<span class="v56-pill info">No exponential blowup mode</span> Requires hypothetical off-axis <code>β &gt; σ</code> (currently <code>β − σ = ${(beta - sigma).toFixed(2)} ≤ 0</code>).`;
        return;
      }
      const gap = beta - sigma;
      const exp2 = 2 * gap;
      const mode = Math.exp(exp2 * U);
      const prefac = 2 * gap;
      const bhat = refData.abs_b_hat_hypothetical_rho;
      const lb = prefac * bhat * bhat * mode;
      out.innerHTML =
        `<strong>Illustrative formula only (no off-axis zero of ζ is known or claimed):</strong> ` +
        `<code>2(β − σ) = ${exp2.toFixed(2)}</code> · ` +
        `<code>e<sup>2(β−σ)U</sup> = ${mode >= 1e6 ? mode.toExponential(3) : mode.toFixed(4)}</code> · ` +
        `Lower bound factor <code>2(β−σ) e<sup>2(β−σ)U</sup> = ${(prefac * mode >= 1e6 ? (prefac * mode).toExponential(3) : (prefac * mode).toFixed(3))}</code> ` +
        `(reference <code>|b̂<sub>σ</sub>| ≈ ${bhat.toFixed(2)}</code> ⇒ <code>‖R<sub>U</sub>‖₂² ≥ ${lb >= 1e6 ? lb.toExponential(3) : lb.toFixed(1)}</code>).`;
    };
    [bEl, sEl, uEl].forEach((inp) => inp.addEventListener("input", render));
    render();
  }

  async function init() {
    if (!el("pxf-renewal-svg")) return;
    let d;
    try {
      d = await loadJson("PTATG_XXXIV_XXXVIII_RESULTS.json");
    } catch (e) {
      el("pxf-nanoda-box").textContent = "Failed to load PTATG_XXXIV_XXXVIII_RESULTS.json: " + e.message;
      return;
    }

    // 1. SVG: log10 G(U) finite vs C_r e^{rU} Key Renewal asymptotic (legend placed cleanly in bottom-right empty area!)
    const sweep = d.ptatg_xxxiv_renewal_majorant.U_sweep;
    const svg = el("pxf-renewal-svg");
    const W = 560, H = 235, PL = 52, PR = 20, PT = 18, PB = 36;
    const uMin = 2.0, uMax = 8.0, yMin = 1.4, yMax = 4.1;
    const xOf = (u) => PL + ((u - uMin) / (uMax - uMin)) * (W - PL - PR);
    const yOf = (lv) => PT + (1 - (lv - yMin) / (yMax - yMin)) * (H - PT - PB);
    const pAsym = sweep.map((p) => `${xOf(p.U).toFixed(1)},${yOf(Math.log10(p.G_asym_Cr_exp_rU)).toFixed(1)}`).join(" ");
    const pMax = sweep.map((p) => `${xOf(p.U).toFixed(1)},${yOf(Math.log10(p.G_finite_max_up_to_U)).toFixed(1)}`).join(" ");
    const pPt = sweep.map((p) => `${xOf(p.U).toFixed(1)},${yOf(Math.log10(p.G_finite_at_U)).toFixed(1)}`).join(" ");
    const dotsMax = sweep.map((p) => `<circle cx="${xOf(p.U).toFixed(1)}" cy="${yOf(Math.log10(p.G_finite_max_up_to_U)).toFixed(1)}" r="3.2" fill="#f59e0b"/>`).join("");
    const dotsPt = sweep.map((p) => `<circle cx="${xOf(p.U).toFixed(1)}" cy="${yOf(Math.log10(p.G_finite_at_U)).toFixed(1)}" r="2.8" fill="#38bdf8"/>`).join("");
    let ticks = "";
    for (let u = 2; u <= 8; u += 1) {
      ticks += `<line x1="${xOf(u).toFixed(1)}" y1="${H - PB}" x2="${xOf(u).toFixed(1)}" y2="${H - PB + 4}" stroke="currentColor" stroke-opacity="0.4"/>`;
      ticks += `<text x="${xOf(u).toFixed(1)}" y="${H - PB + 16}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.78">${u}</text>`;
    }
    for (let lv = 1.5; lv <= 4.01; lv += 0.5) {
      ticks += `<line x1="${PL}" y1="${yOf(lv).toFixed(1)}" x2="${W - PR}" y2="${yOf(lv).toFixed(1)}" stroke="currentColor" stroke-opacity="0.09"/>`;
      ticks += `<text x="${PL - 6}" y="${(yOf(lv) + 3).toFixed(1)}" font-size="10" text-anchor="end" fill="currentColor" opacity="0.78">10^${lv.toFixed(1)}</text>`;
    }
    // Legend strictly in bottom-right clear zone (U in [5.0, 8.0], log10 in [1.5, 2.25] — curves are >= 3.1 there!)
    const lx = xOf(4.85), ly = yOf(2.28);
    const legend =
      `<rect x="${lx.toFixed(1)}" y="${ly.toFixed(1)}" width="248" height="58" rx="6" fill="currentColor" fill-opacity="0.06" stroke="currentColor" stroke-opacity="0.22"/>` +
      `<line x1="${(lx + 10).toFixed(1)}" y1="${(ly + 14).toFixed(1)}" x2="${(lx + 30).toFixed(1)}" y2="${(ly + 14).toFixed(1)}" stroke="#ef4444" stroke-width="2" stroke-dasharray="6,3"/>` +
      `<text x="${(lx + 36).toFixed(1)}" y="${(ly + 18).toFixed(1)}" font-size="10" fill="currentColor">Key Renewal C_r e^(rU) (0 fitted params)</text>` +
      `<line x1="${(lx + 10).toFixed(1)}" y1="${(ly + 31).toFixed(1)}" x2="${(lx + 30).toFixed(1)}" y2="${(ly + 31).toFixed(1)}" stroke="#f59e0b" stroke-width="1.8"/>` +
      `<text x="${(lx + 36).toFixed(1)}" y="${(ly + 35).toFixed(1)}" font-size="10" fill="currentColor">Finite running max G_max(≤ U)</text>` +
      `<line x1="${(lx + 10).toFixed(1)}" y1="${(ly + 48).toFixed(1)}" x2="${(lx + 30).toFixed(1)}" y2="${(ly + 48).toFixed(1)}" stroke="#38bdf8" stroke-width="1.8"/>` +
      `<text x="${(lx + 36).toFixed(1)}" y="${(ly + 52).toFixed(1)}" font-size="10" fill="currentColor">Finite pointwise G(U)</text>`;
    svg.innerHTML =
      `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.4"/>` +
      `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.4"/>` +
      ticks +
      `<polyline fill="none" stroke="#ef4444" stroke-dasharray="6,3" stroke-width="2.1" points="${pAsym}"/>` +
      `<polyline fill="none" stroke="#f59e0b" stroke-width="1.8" points="${pMax}"/>` +
      `<polyline fill="none" stroke="#38bdf8" stroke-width="1.8" points="${pPt}"/>` +
      dotsMax + dotsPt + legend +
      `<text x="${(PL + W - PR) / 2}" y="${H - 6}" font-size="11" text-anchor="middle" fill="currentColor" opacity="0.88">Logarithmic delay scale U = ln(N)</text>`;

    // 2. Renewal sweep table
    el("pxf-renewal-tbody").innerHTML = sweep
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.U.toFixed(1)}</td><td class="v56-num">${r.exp_U.toFixed(1)}</td><td class="v56-num">${r.G_finite_max_up_to_U.toFixed(2)}</td><td class="v56-num">${r.G_finite_at_U.toFixed(2)}</td><td class="v56-num">${r.G_asym_Cr_exp_rU.toFixed(2)}</td><td class="v56-num">${r.ratio_max_to_asym.toFixed(3)}</td><td class="v56-num"><strong>${r.ratio_point_to_asym.toFixed(3)}</strong></td></tr>`
      )
      .join("");

    // 3. L1 norm & T_crit table (PTATG XXXVI)
    el("pxf-tcrit-tbody").innerHTML = d.ptatg_xxxvi_pair_operator.L1_norm_and_low_band_T_crit
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.sigma.toFixed(2)}</td><td class="v56-num">${r.eta_sigma.toFixed(8)}</td><td class="v56-num">${r.L1_norm_exact.toFixed(8)}</td><td class="v56-num">${r.L1_diff_50dps.toExponential(2)}</td><td class="v56-num">${r.one_minus_eta.toFixed(8)}</td><td class="v56-num"><strong>${r.T_crit.toFixed(4)}</strong></td></tr>`
      )
      .join("");

    // 4. Smooth truncation commutator table (PTATG XXXVII)
    const tr = d.ptatg_xxxvii_truncation_and_instability;
    el("pxf-trunc-tbody").innerHTML = tr.truncation_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.t.toFixed(2)}</td><td class="v56-num">${r.t <= tr.U_check ? "t ≤ U (causal 0)" : "t > U"}</td><td class="v56-num">${r.R_U.toExponential(3)}</td><td class="v56-num">${r.comm_rhs.toExponential(3)}</td><td class="v56-num">${r.comm_err.toExponential(2)}</td></tr>`
      )
      .join("");

    el("pxf-ext-tbody").innerHTML = tr.exterior_exp_bound_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.t.toFixed(1)}</td><td class="v56-num">${r.abs_R_U.toFixed(4)}</td><td class="v56-num">${r.exp_bound.toFixed(2)}</td><td class="v56-num"><strong>${r.slack.toFixed(2)}×</strong></td></tr>`
      )
      .join("");

    // 5. Interactive instability formula explorer
    updateInstabilityLab(tr.boundary_instability_ref);

    // 6. Dual-Nanoda receipt
    try {
      const rep = await loadJson("PTATG_XXXIV_XXXVIII_NANODA_REPORT.json");
      el("pxf-nanoda-box").innerHTML =
        `<strong>Dual-Nanoda Receipt:</strong> <code>${esc(rep.status)}</code> · ` +
        `<strong>${rep.module_count}</strong> modules / <strong>${rep.theorem_count}</strong> theorems · ` +
        `<code>${esc(rep.toolchain)}</code> · Axioms: <code>${esc(rep.permitted_axioms.join(", "))}</code> · ` +
        `Export SHA-256: <code>${esc(rep.proofs_sha256.slice(0, 16))}…</code> · ` +
        `Identical stdout: <code>${rep.nanoda_stdout_identical}</code> (<code>${esc(rep.nanoda_1_stdout_sha256.slice(0, 16))}…</code>).`;
    } catch (e) {
      el("pxf-nanoda-box").textContent = "Dual-Nanoda receipt error: " + e.message;
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
