/* SSZ V51-V55 Post-V50 Open-Problems Research Push interactive visualizers */
(function () {
  "use strict";
  const BASE = "data/v55/";
  const el = (id) => document.getElementById(id);

  function renderV52(d) {
    const ltBody = el("v55-lt-tbody");
    ltBody.innerHTML = d.lense_thirring_spin_orbit_control.eos_models.map((r) => `
      <tr>
        <td>${r.eos_model}</td>
        <td class="v55-num">${r.I_A_1e45_gcm2.toFixed(2)}</td>
        <td class="v55-num">${r.omdot_LT_A_deg_yr.toFixed(6)}</td>
        <td class="v55-num">${r.ratio_to_sigma_stat.toFixed(1)}×</td>
        <td class="v55-num">${r.ratio_to_M1_testmass_2PN.toFixed(2)}×</td>
      </tr>`).join("");

    const tm = d.periastron_budget_deg_yr.omdot_2PN_M1_minus_GR_testmass;
    const sig = d.system.omdot_obs_sigma_deg_yr;
    const nu = d.system.nu_sym;
    const slider = el("v55-cnu-slider");
    const updateCnu = () => {
      const cnu = Number(slider.value);
      const val = tm * (1 + cnu * nu);
      el("v55-cnu-val").textContent = (cnu >= 0 ? "+" : "") + cnu.toFixed(1);
      el("v55-cnu-out").innerHTML = `Predicted 2PN shift: <strong>${val.toExponential(3)} deg/yr</strong> (<strong>${(val / sig).toFixed(2)}× σ<sub>stat</sub></strong>; EOS AP4→MPA1 LT uncertainty is <strong>${d.lense_thirring_spin_orbit_control.LT_span_AP4_to_M1_testmass_ratio.toFixed(2)}×</strong> the test-mass signal).`;
    };
    slider.addEventListener("input", updateCnu);
    updateCnu();
  }

  function renderV53(d) {
    const rows = d.H3_fixed_ell0_vacuum_sweep.filter((r) => r.reaches_photon_ring);
    const svg = el("v55-v53-svg");
    const W = 540, H = 225, padL = 52, padR = 24, padT = 20, padB = 34;
    const maxL = 2.85;
    const minB = 4.75, maxB = 5.55;
    const sx = (L) => padL + (L / maxL) * (W - padL - padR);
    const sy = (b) => H - padB - ((b - minB) / (maxB - minB)) * (H - padT - padB);
    const grB = 3 * Math.sqrt(3);
    const pts = rows.map((r) => `${sx(r.L).toFixed(1)},${sy(r.b_crit_over_mu).toFixed(1)}`).join(" ");
    const m87 = d.SgrA_M87_fixed_ell0_test.if_SgrA_on_Lstar_then_M87;
    const crit = d.sanity_check_L_star;
    svg.innerHTML = `
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${sy(grB).toFixed(1)}" x2="${W - padR}" y2="${sy(grB).toFixed(1)}" stroke="#f59e0b" stroke-width="1.5" stroke-dasharray="5 4"/>
      <text x="${W - 148}" y="${(sy(grB) - 5).toFixed(1)}" font-size="10.5" fill="#f59e0b">GR: 3√3 = ${grB.toFixed(4)}</text>
      <polyline points="${pts}" fill="none" stroke="#3b82f6" stroke-width="2.5"/>
      <circle cx="${sx(m87.L).toFixed(1)}" cy="${sy(m87.b_crit_over_mu).toFixed(1)}" r="5" fill="#ef4444"/>
      <text x="${(sx(m87.L) + 8).toFixed(1)}" y="${(sy(m87.b_crit_over_mu) + 12).toFixed(1)}" font-size="10.2" fill="currentColor">M87* if Sgr A* at L*: +4.63%</text>
      <circle cx="${sx(crit.L).toFixed(1)}" cy="${sy(crit.b_crit_over_mu).toFixed(1)}" r="5" fill="#22c55e"/>
      <text x="${(sx(crit.L) - 128).toFixed(1)}" y="${(sy(crit.b_crit_over_mu) - 8).toFixed(1)}" font-size="10.2" fill="currentColor">Sgr A* (L*): −6.14%</text>
      <text x="${W / 2 - 42}" y="${H - 8}" font-size="11" fill="currentColor">L = ℓ₀ / μ</text>
      <text x="6" y="${padT + 8}" font-size="10.5" fill="#3b82f6">b_crit/μ</text>
      <text x="8" y="${sy(5.44).toFixed(1)}" font-size="9.5" fill="currentColor">5.44</text>
      <text x="8" y="${sy(4.88).toFixed(1)}" font-size="9.5" fill="currentColor">4.88</text>
    `;
    const tbody = el("v55-v53-tbody");
    tbody.innerHTML = d.H3_fixed_ell0_vacuum_sweep.map((r) => `
      <tr>
        <td class="v55-num">${r.L.toFixed(6)}</td>
        <td class="v55-num">${r.reaches_photon_ring ? r.b_crit_over_mu.toFixed(5) : "NONE"}</td>
        <td class="v55-num">${r.reaches_photon_ring ? (r.delta_b_crit_vs_GR >= 0 ? "+" : "") + (r.delta_b_crit_vs_GR * 100).toFixed(2) + "%" : "No ring"}</td>
        <td class="v55-num">${r.R_ISCO_over_mu ? r.R_ISCO_over_mu.toFixed(4) : "—"}</td>
      </tr>`).join("");
  }

  function renderV54(d) {
    const gwRows = d.GW150914_matched_filter_SPA_2PN.dphi2_scan;
    const svg = el("v55-gw-svg");
    const W = 540, H = 205, padL = 52, padR = 24, padT = 18, padB = 34;
    const minD = -0.22, maxD = 0.52, minR = 18.0, maxR = 22.0;
    const sx = (x) => padL + ((x - minD) / (maxD - minD)) * (W - padL - padR);
    const sy = (y) => H - padB - ((y - minR) / (maxR - minR)) * (H - padT - padB);
    const pts = gwRows.map((r) => `${sx(r.dphi2_2PN_deform).toFixed(1)},${sy(r.rho_net).toFixed(1)}`).join(" ");
    const gr = gwRows.find((r) => r.dphi2_2PN_deform === 0);
    svg.innerHTML = `
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${sx(0).toFixed(1)}" y1="${padT}" x2="${sx(0).toFixed(1)}" y2="${H - padB}" stroke="#22c55e" stroke-dasharray="4 3"/>
      <polyline points="${pts}" fill="none" stroke="#3b82f6" stroke-width="2.4"/>
      <circle cx="${sx(0).toFixed(1)}" cy="${sy(gr.rho_net).toFixed(1)}" r="4.5" fill="#22c55e"/>
      <text x="${(sx(0) + 8).toFixed(1)}" y="${(sy(gr.rho_net) + 14).toFixed(1)}" font-size="10" fill="currentColor">GR (0): ρ=${gr.rho_net.toFixed(2)}</text>
      <text x="${W / 2 - 90}" y="${H - 8}" font-size="10.5" fill="currentColor">Fixed-(Mc,η) 2PN phase shift δφ₂ (degenerate!)</text>
      <text x="6" y="${padT + 8}" font-size="10.5" fill="#3b82f6">ρ_net</text>
      <text x="8" y="${sy(21.6).toFixed(1)}" font-size="9.5" fill="currentColor">21.6</text>
      <text x="8" y="${sy(18.5).toFixed(1)}" font-size="9.5" fill="currentColor">18.5</text>
    `;

    const niBody = el("v55-nicer-tbody");
    niBody.innerHTML = d.NICER_PSR_J0030_raytraced_2spot.compactness_scan.map((r) => `
      <tr>
        <td class="v55-num">${r.compactness_w.toFixed(2)}</td>
        <td class="v55-num">${r.GR.psi_max_deg.toFixed(1)}°</td>
        <td class="v55-num">${r.M1_W4_0.psi_max_deg.toFixed(1)}°</td>
        <td class="v55-num">${r.GR.chi2_sum_dof48.toFixed(1)}</td>
        <td class="v55-num">${r.M1_W4_0.chi2_sum_dof48.toFixed(1)}</td>
        <td class="v55-num">${(r.delta_chi2_M1_minus_GR >= 0 ? "+" : "") + r.delta_chi2_M1_minus_GR.toFixed(1)}</td>
      </tr>`).join("");
  }

  function renderV55(d) {
    const rows = d.evaluations;
    const svg = el("v55-ptatg-svg");
    const W = 540, H = 205, padL = 52, padR = 24, padT = 18, padB = 34;
    const minLX = Math.log10(rows[0].X), maxLX = Math.log10(rows[rows.length - 1].X);
    const maxR = 78;
    const sx = (X) => padL + ((Math.log10(X) - minLX) / (maxLX - minLX)) * (W - padL - padR);
    const sy = (v) => H - padB - (v / maxR) * (H - padT - padB);
    const pts = rows.map((r) => `${sx(r.X).toFixed(1)},${sy(r.barrier_ratio_L1_over_L2).toFixed(1)}`).join(" ");
    const c_ratio = d.window.C_L1_triangle_asymptotic / Math.sqrt(d.window.C_W_L2_asymptotic);
    const ptsTheo = rows.map((r) => `${sx(r.X).toFixed(1)},${sy(c_ratio * Math.sqrt(r.X)).toFixed(1)}`).join(" ");
    svg.innerHTML = `
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <polyline points="${ptsTheo}" fill="none" stroke="#f59e0b" stroke-width="1.8" stroke-dasharray="5 3"/>
      <polyline points="${pts}" fill="none" stroke="#3b82f6" stroke-width="2.4"/>
      <text x="${W / 2 - 48}" y="${H - 8}" font-size="10.5" fill="currentColor">log₁₀ X (window scale)</text>
      <text x="6" y="${padT + 8}" font-size="10.5" fill="#3b82f6">L¹/L²</text>
      <text x="${padL + 10}" y="${padT + 14}" font-size="10" fill="#f59e0b">Asymptotic ${c_ratio.toFixed(4)}·√X</text>
      <text x="12" y="${sy(71).toFixed(1)}" font-size="9.5" fill="currentColor">71</text>
      <text x="12" y="${sy(5).toFixed(1)}" font-size="9.5" fill="currentColor">5</text>
    `;
  }

  Promise.all([
    fetch(BASE + "V52_PSR_J0737_TWOBODY_RESULTS.json").then((r) => r.json()),
    fetch(BASE + "V53_UNIVERSAL_SCALE_RESULTS.json").then((r) => r.json()),
    fetch(BASE + "V54_RAW_DATA_LIKELIHOOD_RESULTS.json").then((r) => r.json()),
    fetch(BASE + "V55_PTATG_BARRIER_RESULTS.json").then((r) => r.json()),
  ]).then(([v52, v53, v54, v55]) => {
    renderV52(v52);
    renderV53(v53);
    renderV54(v54);
    renderV55(v55);
  }).catch((err) => {
    console.error("V55 load error:", err);
  });
})();
