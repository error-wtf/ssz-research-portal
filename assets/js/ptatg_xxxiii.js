/* PTATG XXXIII interactive data-driven renderer.
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const BASE = "data/ptatg-xxxiii/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const loadJson = async (name) => {
    const r = await fetch(BASE + name, { cache: "no-store" });
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.json();
  };

  async function init() {
    if (!el("px33-svg")) return;
    let d;
    try {
      d = await loadJson("PTATG_XXXIII_DELAY_RESULTS.json");
    } catch (e) {
      el("px33-nanoda-box").textContent = "Failed to load PTATG_XXXIII_DELAY_RESULTS.json: " + e.message;
      return;
    }

    // 1. SVG: log10(|g|+1) vs log10(G_abs+1) across t in [0, 7]
    const prof = d.delay_plot_profile;
    const svg = el("px33-svg");
    const W = 560, H = 225, PL = 48, PR = 20, PT = 18, PB = 34;
    const xOf = (t) => PL + (t / 7.0) * (W - PL - PR);
    const yOf = (lv) => PT + (1 - lv / 3.8) * (H - PT - PB);
    const pSig = prof.map((p) => `${xOf(p.t).toFixed(1)},${yOf(Math.log10(Math.abs(p.g_signed) + 1)).toFixed(1)}`).join(" ");
    const pMaj = prof.map((p) => `${xOf(p.t).toFixed(1)},${yOf(Math.max(0, Math.log10(Math.pow(10, p.G_abs_log10) + 1))).toFixed(1)}`).join(" ");
    let ticks = "";
    for (let t = 0; t <= 7; t += 1) {
      ticks += `<text x="${xOf(t).toFixed(1)}" y="${H - PB + 14}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.75">${t}</text>`;
    }
    for (let lv = 0; lv <= 3; lv += 1) {
      ticks += `<text x="${PL - 6}" y="${(yOf(lv) + 3).toFixed(1)}" font-size="10" text-anchor="end" fill="currentColor" opacity="0.75">10^${lv}</text>`;
    }
    svg.innerHTML =
      `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
      `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
      ticks +
      `<polyline fill="none" stroke="#ef4444" stroke-dasharray="5,3" stroke-width="2" points="${pMaj}"/>` +
      `<polyline fill="none" stroke="#38bdf8" stroke-width="1.8" points="${pSig}"/>` +
      `<text x="${PL + 85}" y="${PT + 14}" font-size="11" fill="#ef4444">Unsigned majorant G_abs(t) (explodes)</text>` +
      `<text x="${PL + 85}" y="${PT + 30}" font-size="11" fill="#38bdf8">Signed delay state |g(t)| + 1</text>` +
      `<text x="${W / 2}" y="${H - 6}" font-size="11" text-anchor="middle" fill="currentColor" opacity="0.85">Logarithmic delay scale t = ln(N)</text>`;

    // 2. Energy table
    el("px33-energy-tbody").innerHTML = d.stability_diagnostics_signed_vs_unsigned
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.U.toFixed(1)}</td><td class="v56-num">${r.N_equiv.toFixed(1)}</td><td class="v56-num">${r.max_abs_g_signed.toFixed(2)}</td><td class="v56-num">${r.max_G_unsigned_majorant.toFixed(1)}</td><td class="v56-num"><strong>${r.ratio_majorant_to_signed.toFixed(1)}×</strong></td><td class="v56-num">${r["J_sig_0.55"].toFixed(1)}</td><td class="v56-num">${r["J_sig_0.75"].toFixed(1)}</td><td class="v56-num">${r["J_sig_1.05"].toFixed(1)}</td></tr>`
      )
      .join("");

    // 3. Delay pointwise table
    el("px33-delay-tbody").innerHTML = d.delay_pointwise_checks
      .map(
        (r) =>
          `<tr><td class="v56-num">${r.t.toFixed(2)}</td><td class="v56-num">${r.n_max}</td><td class="v56-num">${r.g_lhs.toFixed(6)}</td><td class="v56-num">${r.source_w_diff.toFixed(6)}</td><td class="v56-num">${r.feedback_sum.toFixed(6)}</td><td class="v56-num">${r.abs_err.toExponential(2)}</td></tr>`
      )
      .join("");

    // 4. Nanoda receipt
    try {
      const rep = await loadJson("PTATG_XXXIII_NANODA_REPORT.json");
      el("px33-nanoda-box").innerHTML = `<strong>Dual-Nanoda Receipt:</strong> <code>${esc(rep.status)}</code> · <strong>${rep.module_count}</strong> module / <strong>${rep.theorem_count}</strong> theorems · <code>${esc(rep.toolchain)}</code> · Axioms: <code>${esc(rep.permitted_axioms.join(", "))}</code> · Export SHA-256: <code>${esc(rep.proofs_sha256.slice(0, 16))}…</code> · Identical stdout: <code>${rep.nanoda_stdout_identical}</code> (<code>${esc(rep.nanoda_1_stdout_sha256.slice(0, 16))}…</code>).`;
    } catch (e) {
      el("px33-nanoda-box").textContent = "Dual-Nanoda receipt error: " + e.message;
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
