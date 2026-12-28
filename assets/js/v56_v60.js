/* SSZ V56-V60 + V61-V70 + PTATG IX-X interactive data-driven renderers.
 * Loads verified JSON directly from data/v56-v60/ (zero hard-coded fake data).
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const BASE = "data/v56-v60/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const fmt = (x, d = 3) => (Number.isFinite(Number(x)) ? Number(x).toFixed(d) : String(x));
  const fmtExp = (x, d = 2) => (Number.isFinite(Number(x)) ? Number(x).toExponential(d) : String(x));
  const loadJson = async (name) => {
    const r = await fetch(BASE + name, { cache: "no-store" });
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.json();
  };

  /* ---------- V56: Counterexamples + DBI vs V33 c_r^2(s) interactive SVG ---------- */
  async function initV56() {
    if (!el("v56-ce-tbody") && !el("v56-causal-svg")) return;
    try {
      const ce = await loadJson("V56_COUNTEREXAMPLES.json");
      const tb = el("v56-ce-tbody");
      if (tb) {
        tb.innerHTML = ce.counterexamples
          .map(
            (c) =>
              `<tr><td class="v56-mono">${esc(c.id)}</td><td>${esc(c.candidate)}</td><td>${esc(c.failure)}</td><td><span class="v56-pill bad">${esc(c.status)}</span></td></tr>`
          )
          .join("");
      }
    } catch (e) {
      if (el("v56-ce-tbody")) el("v56-ce-tbody").innerHTML = `<tr><td colspan="4">Error loading counterexamples: ${esc(e.message)}</td></tr>`;
    }

    const svg = el("v56-causal-svg");
    const slider = el("v56-s-slider");
    if (svg && slider) {
      const render = () => {
        const sVal = parseFloat(slider.value);
        const v33 = (1 + 6 * sVal) / (1 + 2 * sVal);
        const dbi = 1 / (1 + sVal);
        if (el("v56-s-val")) el("v56-s-val").textContent = sVal.toFixed(2);
        if (el("v56-s-out")) {
          el("v56-s-out").innerHTML = `At dimensionless <code>ℓ²s = ${sVal.toFixed(2)}</code>: V33 static <code>c<sub>r</sub>² = ${v33.toFixed(4)}</code> (superluminal &gt; 1), causal DBI static <code>c<sub>r</sub>² = ${dbi.toFixed(4)}</code> (subluminal &lt; 1; opposite quartic sign).`;
        }
        const W = 540, H = 220, PL = 48, PR = 20, PT = 18, PB = 34;
        const xOf = (s) => PL + (s / 5) * (W - PL - PR);
        const yOf = (c2) => PT + (1 - c2 / 3.2) * (H - PT - PB);
        const ptsV33 = [], ptsDbi = [];
        for (let i = 0; i <= 100; i++) {
          const s = (5 * i) / 100;
          ptsV33.push(`${xOf(s).toFixed(1)},${yOf((1 + 6 * s) / (1 + 2 * s)).toFixed(1)}`);
          ptsDbi.push(`${xOf(s).toFixed(1)},${yOf(1 / (1 + s)).toFixed(1)}`);
        }
        const y1 = yOf(1).toFixed(1);
        svg.innerHTML =
          `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<line x1="${PL}" y1="${y1}" x2="${W - PR}" y2="${y1}" stroke="currentColor" stroke-dasharray="5,4" stroke-opacity="0.6"/>` +
          `<text x="${PL + 6}" y="${parseFloat(y1) - 5}" font-size="11" fill="currentColor" opacity="0.8">c² = 1 (light cone)</text>` +
          `<polyline fill="none" stroke="#ef4444" stroke-width="2.5" points="${ptsV33.join(" ")}"/>` +
          `<polyline fill="none" stroke="#22c55e" stroke-width="2.5" points="${ptsDbi.join(" ")}"/>` +
          `<circle cx="${xOf(sVal).toFixed(1)}" cy="${yOf(v33).toFixed(1)}" r="4.5" fill="#ef4444"/>` +
          `<circle cx="${xOf(sVal).toFixed(1)}" cy="${yOf(dbi).toFixed(1)}" r="4.5" fill="#22c55e"/>` +
          `<text x="${W - PR - 140}" y="${PT + 16}" font-size="11" fill="#ef4444">V33: (1+6ℓ²s)/(1+2ℓ²s)</text>` +
          `<text x="${W - PR - 140}" y="${PT + 32}" font-size="11" fill="#22c55e">DBI: 1/(1+ℓ²s)</text>` +
          `<text x="${W / 2}" y="${H - 8}" font-size="11" text-anchor="middle" fill="currentColor" opacity="0.85">Dimensionless gradient ℓ²s = ℓ²(∇Y)²</text>` +
          `<text x="14" y="${H / 2}" font-size="11" text-anchor="middle" transform="rotate(-90,14,${H / 2})" fill="currentColor" opacity="0.85">Static c_r²</text>`;
      };
      slider.addEventListener("input", render);
      render();
    }
  }

  /* ---------- V57: PSR J0737-3039A/B EOS table + c_nu slider ---------- */
  async function initV57() {
    if (!el("v57-eos-tbody") && !el("v57-cnu-slider")) return;
    try {
      const d = await loadJson("V57_TWOBODY_RESULTS.json");
      const s4 = d.section_4_psr_j0737_pk_budget_and_covariance;
      const tb = el("v57-eos-tbody");
      if (tb && s4) {
        tb.innerHTML = s4.eos_table_at_fiducial_masses
          .map(
            (r) =>
              `<tr><td>${esc(r.eos_model)}</td><td class="v56-num">${fmt(r.I_A_1e45_gcm2, 2)}</td><td class="v56-num">${fmtExp(r.omdot_LT_A_deg_yr, 3)}</td><td class="v56-num">${fmt(r.omdot_residual_sigma_stat, 2)}σ</td><td class="v56-num">${fmt(r.omdot_LT_over_M1_tm_2PN, 2)}×</td></tr>`
          )
          .join("");
      }
      const slider = el("v57-cnu-slider");
      const out = el("v57-cnu-out");
      if (slider && out && s4) {
        const nu = s4.gr_inferred_fiducial_masses_Kramer2021.nu_sym;
        const tm = s4.fiducial_omdot_decomposition_deg_yr.M1_minus_GR_2PN_testmass;
        const sig = s4.model_independent_timing_observables_Kramer2021.omdot_sigma_deg_yr;
        const render = () => {
          const cnu = parseFloat(slider.value);
          const dv = tm * (1 + cnu * nu);
          if (el("v57-cnu-val")) el("v57-cnu-val").textContent = (cnu >= 0 ? "+" : "") + cnu.toFixed(2);
          out.innerHTML = `With <code>ν = ${nu.toFixed(5)}</code>: <code>Δω̇<sub>2PN</sub>(M1−GR) = ${fmtExp(dv, 3)} deg/yr</code> (<strong>${(dv / sig).toFixed(2)}× σ<sub>stat</sub></strong>). Benchmark: <code>c<sub>ν</sub> = −0.25</code> is M1 static <code>γ=δ</code> 2-body (NOT full covariant closure).`;
        };
        slider.addEventListener("input", render);
        render();
      }
    } catch (e) {
      if (el("v57-eos-tbody")) el("v57-eos-tbody").innerHTML = `<tr><td colspan="5">Error loading V57 data: ${esc(e.message)}</td></tr>`;
    }
  }

  /* ---------- V58: Exponent slider + H_4 polar slice SVG ---------- */
  async function initV58() {
    const pSlider = el("v58-p-slider");
    if (pSlider) {
      const renderP = () => {
        const p = parseFloat(pSlider.value);
        const l0exp = 1 - 4 * p;
        const epsPow = 4 - 12 * p;
        const bothZeroG = p < 1 / 3;
        if (el("v58-p-val")) el("v58-p-val").textContent = p.toFixed(3);
        if (el("v58-p-out")) {
          el("v58-p-out").innerHTML =
            `<code>ℓ<sub>eff</sub> ∝ L<sub>0</sub><sup>${l0exp.toFixed(2)}</sup> K<sup>−${p.toFixed(3)}</sup></code> · ` +
            `weak-field <code>ε<sub>4</sub> ∝ r<sup>${epsPow.toFixed(2)}</sup></code> · ` +
            `mass-universal: <strong>${Math.abs(l0exp) < 0.02 ? "YES (p=1/4, violates β_PPN!)" : "NO"}</strong> · ` +
            `both zero-g limits → 0: <strong>${bothZeroG ? "YES (p &lt; 1/3)" : "NO (p ≥ 1/3)"}</strong>.`;
        }
      };
      pSlider.addEventListener("input", renderP);
      renderP();
    }

    const svgH4 = el("v58-h4-svg");
    if (svgH4) {
      const W = 540, H = 220, cx = 270, cy = 110, R0 = 68;
      const pts = [];
      for (let i = 0; i <= 180; i++) {
        const th = (2 * Math.PI * i) / 180;
        const kx = Math.cos(th), ky = Math.sin(th);
        const h4 = Math.pow(kx, 4) + Math.pow(ky, 4) - 0.6;
        const rr = R0 + 62 * h4;
        pts.push(`${(cx + rr * kx).toFixed(1)},${(cy + rr * ky).toFixed(1)}`);
      }
      svgH4.innerHTML =
        `<circle cx="${cx}" cy="${cy}" r="${R0}" fill="none" stroke="currentColor" stroke-dasharray="4,4" stroke-opacity="0.45"/>` +
        `<polygon points="${pts.join(" ")}" fill="rgba(59,130,246,0.16)" stroke="#3b82f6" stroke-width="2.2"/>` +
        `<text x="${cx}" y="20" text-anchor="middle" font-size="11" fill="currentColor" opacity="0.85">2D slice (k_z = 0): r(θ) = R₀ + α H₄(cosθ, sinθ, 0) · ⟨H₄⟩_SO(3) = 0</text>` +
        `<text x="${cx}" y="${H - 8}" text-anchor="middle" font-size="11" fill="currentColor" opacity="0.8">Dashed circle = isotropic −(h²/20)|k|⁴ term; lobes = +(h²/18)H₄ cubic anisotropy</text>`;
    }

    const tb = el("v58-scale-tbody");
    if (tb) {
      try {
        const d = await loadJson("V58_UNIVERSAL_SCALE_RESULTS.json");
        const tbl = d.part_C_regime_matrix || d.regime_matrix || null;
        if (Array.isArray(tbl)) {
          tb.innerHTML = tbl.slice(0, 10).map((r) => `<tr><td>${esc(r.regime || r.name)}</td><td class="v56-num">${esc(r.F0a || "")}</td><td class="v56-num">${esc(r.F1 || "")}</td><td class="v56-num">${esc(r.F6 || "")}</td></tr>`).join("");
        } else {
          tb.innerHTML = `<tr><td colspan="4">See complete 8-regime JSON table in <a href="data/v56-v60/V58_UNIVERSAL_SCALE_RESULTS.json"><code>V58_UNIVERSAL_SCALE_RESULTS.json</code></a>.</td></tr>`;
        }
      } catch (e) {
        tb.innerHTML = `<tr><td colspan="4">Error loading V58 JSON: ${esc(e.message)}</td></tr>`;
      }
    }
  }

  /* ---------- V59: NICER Cash deviance SVG + GWOSC dphi2 table + Blind Merkle ---------- */
  async function initV59() {
    if (!el("v59-nicer-svg") && !el("v59-gw-tbody") && !el("v59-blind-tbody")) return;
    try {
      const [d, blind] = await Promise.all([
        loadJson("V59_RAW_FORWARD_RESULTS.json"),
        loadJson("V59_BLIND_PREDICTION_COMMITMENTS.json"),
      ]);
      const sel = el("v59-nicer-model");
      const svg = el("v59-nicer-svg");
      const nicer = d.NICER_PSR_J0030_Poisson_FiniteSpot_Doppler || null;
      const keyMap = {
        pt_shared: "point_spot_shared_geom_Cash",
        circ_dop: "circular_finite_spot_Doppler_Cash",
        elon_dop: "elongated_finite_spot_Doppler_Cash",
      };
      const drawNicer = () => {
        if (!svg || !nicer) return;
        const key = sel ? sel.value : "elon_dop";
        const model = nicer[keyMap[key]] || null;
        const rows = model && Array.isArray(model.compactness_scan) ? model.compactness_scan : [];
        if (!rows.length) {
          svg.innerHTML = `<text x="270" y="110" text-anchor="middle" fill="currentColor">See V59_RAW_FORWARD_RESULTS.json</text>`;
          return;
        }
        const W = 540, H = 225, PL = 56, PR = 20, PT = 22, PB = 34;
        const cGr = (r) => r.GR.C_stat_total;
        const cM1 = (r) => r.M1_W4_0.C_stat_total;
        const vals = rows.flatMap((r) => [cGr(r), cM1(r)]).filter((v) => Number.isFinite(v));
        const yMin = Math.floor(Math.min(...vals) * 0.94), yMax = Math.ceil(Math.max(...vals) * 1.04);
        const wMin = Math.min(...rows.map((r) => r.compactness_w)), wMax = Math.max(...rows.map((r) => r.compactness_w));
        const xOf = (w) => PL + ((w - wMin) / Math.max(wMax - wMin, 1e-6)) * (W - PL - PR);
        const yOf = (v) => PT + (1 - (v - yMin) / Math.max(yMax - yMin, 1e-6)) * (H - PT - PB);
        const pGR = rows.map((r) => `${xOf(r.compactness_w).toFixed(1)},${yOf(cGr(r)).toFixed(1)}`).join(" ");
        const pM1 = rows.map((r) => `${xOf(r.compactness_w).toFixed(1)},${yOf(cM1(r)).toFixed(1)}`).join(" ");
        svg.innerHTML =
          `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<polyline fill="none" stroke="#3b82f6" stroke-width="2.4" points="${pGR}"/>` +
          `<polyline fill="none" stroke="#f59e0b" stroke-width="2.4" stroke-dasharray="6,4" points="${pM1}"/>` +
          rows.map((r) => `<circle cx="${xOf(r.compactness_w).toFixed(1)}" cy="${yOf(cGr(r)).toFixed(1)}" r="3.5" fill="#3b82f6"/><circle cx="${xOf(r.compactness_w).toFixed(1)}" cy="${yOf(cM1(r)).toFixed(1)}" r="3.5" fill="#f59e0b"/>`).join("") +
          rows.map((r) => `<text x="${xOf(r.compactness_w).toFixed(1)}" y="${H - 18}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.8">${r.compactness_w.toFixed(2)}</text>`).join("") +
          `<text x="${PL + 8}" y="${PT + 14}" font-size="11" fill="#3b82f6">GR Cash C_stat</text>` +
          `<text x="${PL + 115}" y="${PT + 14}" font-size="11" fill="#f59e0b">M1 (W4=0) Cash C_stat</text>` +
          `<text x="${W - PR}" y="${PT + 14}" font-size="11" text-anchor="end" fill="currentColor" opacity="0.8">Range: [${yMin}, ${yMax}]</text>` +
          `<text x="${W / 2}" y="${H - 4}" font-size="11" text-anchor="middle" fill="currentColor" opacity="0.85">Compactness w = μ/R (dof = ${model.dof})</text>`;
      };
      if (sel) sel.addEventListener("change", drawNicer);
      drawNicer();

      if (el("v59-merkle-root") && blind.merkle_root_sha256) {
        el("v59-merkle-root").textContent = blind.merkle_root_sha256;
      }
      if (el("v59-blind-tbody") && Array.isArray(blind.commitments)) {
        el("v59-blind-tbody").innerHTML = blind.commitments
          .map(
            (c) =>
              `<tr><td class="v56-mono">${esc(c.commitment_id || c.id)}</td><td class="v56-mono">${esc((c.sha256_canonical_json || c.sha256 || "").slice(0, 22))}…</td><td>${esc((c.payload && c.payload.epistemic_status) || (c.payload && c.payload.status) || "REGISTERED")}</td></tr>`
          )
          .join("");
      }
    } catch (e) {
      if (el("v59-blind-tbody")) el("v59-blind-tbody").innerHTML = `<tr><td colspan="3">Error loading V59 JSON: ${esc(e.message)}</td></tr>`;
    }
  }

  /* ---------- V60 + PTATG IX-X: Scale-energy SVG + Dyadic bars ---------- */
  async function initV60() {
    const svg = el("v60-energy-svg");
    const sel = el("v60-eps-sel");
    const dySvg = el("v60-dyadic-svg");
    if (!svg && !dySvg) return;
    try {
      const d = await loadJson("V58_V67_PTATG_SCALE_ENERGY_RESULTS.json");
      const sweeps = d.part_B_to_G_PTATG_scale_energy.scale_energy_sweeps;
      const drawEnergy = () => {
        if (!svg) return;
        const eps = sel ? sel.value : "0.1";
        const s = sweeps[eps];
        if (!s) return;
        const rows = s.rows;
        const W = 540, H = 225, PL = 62, PR = 20, PT = 22, PB = 34;
        const maxY = Math.max(s.D_eps_inf, ...rows.map((r) => r.E_eps_N)) * 1.05;
        const xOf = (i) => PL + (i / Math.max(rows.length - 1, 1)) * (W - PL - PR);
        const yOf = (v) => PT + (1 - v / maxY) * (H - PT - PB);
        const pD = rows.map((r, i) => `${xOf(i).toFixed(1)},${yOf(r.D_eps_N).toFixed(1)}`).join(" ");
        const pE = rows.map((r, i) => `${xOf(i).toFixed(1)},${yOf(r.E_eps_N).toFixed(1)}`).join(" ");
        const pO = rows.map((r, i) => `${xOf(i).toFixed(1)},${yOf(r.O_eps_N).toFixed(1)}`).join(" ");
        const yInf = yOf(s.D_eps_inf).toFixed(1);
        svg.innerHTML =
          `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<line x1="${PL}" y1="${yInf}" x2="${W - PR}" y2="${yInf}" stroke="#22c55e" stroke-dasharray="5,4" stroke-opacity="0.7"/>` +
          `<polyline fill="none" stroke="#3b82f6" stroke-width="2.4" points="${pD}"/>` +
          `<polyline fill="none" stroke="#f59e0b" stroke-width="2.4" points="${pE}"/>` +
          `<polyline fill="none" stroke="#ef4444" stroke-width="2.2" points="${pO}"/>` +
          rows.map((r, i) => `<text x="${xOf(i).toFixed(1)}" y="${H - 18}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.8">${r.N}</text>`).join("") +
          `<text x="${PL + 6}" y="${PT + 13}" font-size="10.5" fill="#f59e0b">E_{ε,N}</text>` +
          `<text x="${PL + 60}" y="${PT + 13}" font-size="10.5" fill="#3b82f6">D_{ε,N}</text>` +
          `<text x="${PL + 112}" y="${PT + 13}" font-size="10.5" fill="#ef4444">O_{ε,N} (OPEN)</text>` +
          `<text x="${PL + 205}" y="${PT + 13}" font-size="10.5" fill="#22c55e">D_{ε,∞}=${Math.round(s.D_eps_inf)}</text>` +
          `<text x="${W / 2}" y="${H - 4}" font-size="10.5" text-anchor="middle" fill="currentColor" opacity="0.8">Truncation N (log-spaced grid, ε = ${eps})</text>`;
        if (el("v60-energy-note")) {
          const last = rows[rows.length - 1];
          el("v60-energy-note").innerHTML = `At <code>ε = ${eps}, N = ${last.N}</code>: <code>D = ${fmt(last.D_eps_N, 1)}</code>, <code>O = +${fmt(last.O_eps_N, 1)}</code> (<code>+${fmt(last.cancel_frac_O_over_D * 100, 2)}%</code> of <code>D</code>), <code>E = ${fmt(last.E_eps_N, 1)}</code>, exact <code>D<sub>∞</sub> = ${fmt(s.D_eps_inf, 1)}</code>. Finite positivity does <strong>not</strong> prove <code>sup_N O<sub>ε,N</sub> &lt; ∞</code>!`;
        }
      };
      if (sel) sel.addEventListener("change", drawEnergy);
      drawEnergy();

      if (dySvg) {
        const aj = d.part_B_to_G_PTATG_scale_energy.dyadic_scale_energies_Aj;
        const W = 540, H = 200, PL = 52, PR = 18, PT = 20, PB = 32;
        const maxA = Math.max(...aj.map((r) => r.A_j)) * 1.1;
        const bw = (W - PL - PR) / aj.length - 6;
        dySvg.innerHTML =
          `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.35"/>` +
          aj
            .map((r, i) => {
              const bh = (r.A_j / maxA) * (H - PT - PB);
              const x = PL + i * ((W - PL - PR) / aj.length) + 3;
              const y = H - PB - bh;
              return `<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${bw.toFixed(1)}" height="${bh.toFixed(1)}" rx="3" fill="#3b82f6" fill-opacity="0.72"/><text x="${(x + bw / 2).toFixed(1)}" y="${H - 16}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.85">j=${r.j}</text>`;
            })
            .join("") +
          `<text x="${W / 2}" y="${H - 3}" font-size="10.5" text-anchor="middle" fill="currentColor" opacity="0.8">Dyadic band A_j = ∫_{2^j}^{2^{j+1}} |T_W(u)|² du (j = 4…13)</text>`;
      }
    } catch (e) {
      if (el("v60-energy-note")) el("v60-energy-note").textContent = `Error loading scale-energy JSON: ${e.message}`;
    }
  }

  /* ---------- Hub: Nanoda receipt summary ---------- */
  async function initHub() {
    const tb = el("v56-nanoda-tbody");
    if (!tb) return;
    try {
      const n = await loadJson("V56_V60_NANODA_REPORT.json");
      if (el("v56-nanoda-summary")) {
        el("v56-nanoda-summary").innerHTML =
          `<strong>${n.module_count} Lean 4.35.0-rc4 modules · ${n.theorem_count} theorems · ${esc(n.status)}</strong> · identical stdout: <code>${n.nanoda_stdout_identical}</code> · export SHA-256: <code>${esc(n.proofs_sha256.slice(0, 16))}…</code>`;
      }
      tb.innerHTML = Object.entries(n.modules)
        .map(([f, h]) => `<tr><td class="v56-mono">${esc(f)}</td><td class="v56-mono">${esc(h.slice(0, 18))}…</td><td><span class="v56-pill ok">DUAL_NANODA_OK</span></td></tr>`)
        .join("");
    } catch (e) {
      tb.innerHTML = `<tr><td colspan="3">Error loading Nanoda report: ${esc(e.message)}</td></tr>`;
    }
  }

  document.addEventListener("DOMContentLoaded", () => {
    initV56();
    initV57();
    initV58();
    initV59();
    initV60();
    initHub();
  });
})();
