/* SSZ V50 Consolidated Theory interactive visualizers */
(function () {
  "use strict";
  const BASE = "data/v50/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  // Normal CDF approximation (Abramowitz & Stegun 7.1.26, error < 1.5e-7)
  function normCdf(x) {
    const sign = x < 0 ? -1 : 1;
    const z = Math.abs(x) / Math.SQRT2;
    const t = 1 / (1 + 0.3275911 * z);
    const a1 = 0.254829592, a2 = -0.284496736, a3 = 1.421413741, a4 = -1.453152027, a5 = 1.061405429;
    const erf = 1 - (((((a5 * t + a4) * t) + a3) * t + a2) * t + a1) * t * Math.exp(-z * z);
    return 0.5 * (1 + sign * erf);
  }

  let familiesData = null;

  function renderFamily(key) {
    if (!familiesData || !familiesData[key]) return;
    document.querySelectorAll(".v50-tab[data-lam]").forEach((btn) => {
      btn.classList.toggle("active", btn.getAttribute("data-lam") === key);
    });
    const fam = familiesData[key];
    const rows = fam.rows;
    const tbody = el("v50-rot-tbody");
    tbody.innerHTML = rows.map((r) => `
      <tr>
        <td class="v50-num">${r.delta.toFixed(4)}</td>
        <td class="v50-num">${r.mu_over_a0.toFixed(5)}</td>
        <td class="v50-num">${r.compactness.toFixed(4)}</td>
        <td class="v50-num">${(r.binding_frac >= 0 ? "+" : "") + r.binding_frac.toFixed(4)}</td>
        <td class="v50-num">${r.I_over_muRs2.toFixed(5)}</td>
        <td class="v50-num">${r.omega_c_over_Omega.toFixed(4)}</td>
        <td class="v50-num">${r.Fs_over_2rs.toFixed(4)}</td>
      </tr>`).join("");

    const svg = el("v50-rot-svg");
    const W = 540, H = 225, padL = 52, padR = 52, padT = 18, padB = 34;
    const maxD = Math.max(...rows.map((r) => r.delta));
    const maxM = Math.max(...rows.map((r) => r.mu_over_a0)) * 1.12;
    const sx = (d) => padL + (d / maxD) * (W - padL - padR);
    const syM = (m) => H - padB - (m / maxM) * (H - padT - padB);
    const syI = (v) => H - padB - ((v - 0.24) / 0.28) * (H - padT - padB);
    const ptsM = rows.map((r) => `${sx(r.delta).toFixed(1)},${syM(r.mu_over_a0).toFixed(1)}`).join(" ");
    const ptsI = rows.map((r) => `${sx(r.delta).toFixed(1)},${syI(r.I_over_muRs2).toFixed(1)}`).join(" ");
    const tp = fam.turning_point;
    const tpMarker = fam.turning_point_found_in_0p4_2p0
      ? `<circle cx="${sx(tp.delta).toFixed(1)}" cy="${syM(tp.mu_over_a0).toFixed(1)}" r="5" fill="#f59e0b" stroke="currentColor" stroke-width="1"/>
         <text x="${Math.min(sx(tp.delta) + 8, W - 180).toFixed(1)}" y="${Math.max(syM(tp.mu_over_a0) - 8, 28).toFixed(1)}" font-size="10.5" fill="currentColor">TP δ⋆=${tp.delta.toFixed(3)}, μ⋆=${tp.mu_over_a0.toFixed(4)}</text>`
      : "";
    svg.innerHTML = `
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <polyline points="${ptsM}" fill="none" stroke="#3b82f6" stroke-width="2.5"/>
      <polyline points="${ptsI}" fill="none" stroke="#22c55e" stroke-width="2.2" stroke-dasharray="5 3"/>
      ${tpMarker}
      <text x="${W / 2 - 60}" y="${H - 8}" font-size="11" fill="currentColor">Central enthalpy δ = ln(1+2κn_c)</text>
      <text x="8" y="${padT + 8}" font-size="10.5" fill="#3b82f6">μ/a₀</text>
      <text x="${W - 48}" y="${padT + 8}" font-size="10.5" fill="#22c55e">I/μR²</text>
      <text x="12" y="${H - padB + 4}" font-size="10" fill="currentColor" opacity="0.7">0</text>
      <text x="${W - 46}" y="${H - padB + 4}" font-size="10" fill="#22c55e" opacity="0.8">0.24</text>
    `;
  }

  function renderCosmology(cosmo) {
    const svg = el("v50-cosmo-svg");
    const tbody = el("v50-cosmo-tbody");
    if (tbody) {
      tbody.innerHTML = cosmo.distance_curves.map((c) => `
        <tr>
          <td class="v50-num">${c.z.toFixed(1)}</td>
          <td class="v50-num">${c.H_over_H0_LCDM.toFixed(3)}</td>
          <td class="v50-num">${c.H_over_H0_V39_dust.toFixed(3)}</td>
          <td class="v50-num">${c.DL_H0_over_c_LCDM.toFixed(4)}</td>
          <td class="v50-num">${c.DL_H0_over_c_V39_dust.toFixed(4)}</td>
          <td class="v50-num">${(c.delta_mu_mag_V39_minus_LCDM >= 0 ? "+" : "") + c.delta_mu_mag_V39_minus_LCDM.toFixed(3)}</td>
        </tr>`).join("");
    }
    if (!svg) return;
    const pts = cosmo.scale_factor_trajectories;
    const W = 540, H = 220, padL = 48, padR = 20, padT = 18, padB = 34;
    const minT = pts[0].tau_H0, maxT = pts[pts.length - 1].tau_H0;
    const maxA = Math.max(...pts.map((p) => Math.max(p.a_V39_dust, p.a_GR_EdS))) * 1.08;
    const sx = (t) => padL + ((t - minT) / (maxT - minT)) * (W - padL - padR);
    const sy = (a) => H - padB - (a / maxA) * (H - padT - padB);
    const lineV39 = pts.map((p) => `${sx(p.tau_H0).toFixed(1)},${sy(p.a_V39_dust).toFixed(1)}`).join(" ");
    const lineGR = pts.map((p) => `${sx(p.tau_H0).toFixed(1)},${sy(p.a_GR_EdS).toFixed(1)}`).join(" ");
    svg.innerHTML = `
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${sx(0).toFixed(1)}" y1="${padT}" x2="${sx(0).toFixed(1)}" y2="${H - padB}" stroke="currentColor" stroke-dasharray="3 3" opacity="0.4"/>
      <polyline points="${lineV39}" fill="none" stroke="#ef4444" stroke-width="2.5"/>
      <polyline points="${lineGR}" fill="none" stroke="#3b82f6" stroke-width="2.2" stroke-dasharray="5 3"/>
      <text x="${padL + 10}" y="${padT + 14}" font-size="11" fill="#ef4444">— V39 dust bounce (a_min=${cosmo.a_bounce_min.toFixed(3)})</text>
      <text x="${padL + 10}" y="${padT + 30}" font-size="11" fill="#3b82f6">-- GR Einstein–de Sitter</text>
      <text x="${W / 2 - 36}" y="${H - 8}" font-size="11" fill="currentColor">Proper time H₀ τ</text>
      <text x="10" y="${padT + 10}" font-size="11" fill="currentColor">a(τ)</text>
    `;
  }

  function updateFisher() {
    const dEl = el("v50-f-delta"), nEl = el("v50-f-n"), rEl = el("v50-f-rho");
    if (!dEl || !nEl || !rEl) return;
    const delta = parseFloat(dEl.value);
    const N = parseInt(nEl.value, 10);
    const rho = parseFloat(rEl.value);
    el("v50-fv-delta").textContent = `${delta.toFixed(2)} σ`;
    el("v50-fv-n").textContent = String(N);
    el("v50-fv-rho").textContent = rho.toFixed(2);
    const nEff = N / (1 + (N - 1) * rho);
    const D = Math.sqrt(nEff) * delta;
    const pwr = normCdf(-1.95996398454 - D) + (1 - normCdf(1.95996398454 - D));
    el("v50-fo-neff").textContent = nEff.toFixed(2);
    el("v50-fo-D").textContent = `${D.toFixed(2)} σ`;
    el("v50-fo-pwr").textContent = `${(pwr * 100).toFixed(2)}%`;
  }

  function renderPrograms(progs) {
    const tbody = el("v50-prog-tbody");
    if (!tbody) return;
    tbody.innerHTML = progs.map((p) => {
      const cls = p.forward_model_status.includes("OBSTRUCT") ? "bad"
        : p.forward_model_status.includes("READY") ? "info" : "warn";
      return `<tr>
        <td><strong>${esc(p.program)}</strong></td>
        <td>${esc(p.observable)}</td>
        <td class="v50-mono">${esc(p.leading_M1_minus_GR)}</td>
        <td><span class="v50-pill ${cls}">${esc(p.forward_model_status)}</span></td>
      </tr>`;
    }).join("");
  }

  function renderNanoda(rep) {
    const tbody = el("v50-nanoda-tbody");
    if (!tbody || !rep) return;
    tbody.innerHTML = rep.replays.map((r) => `
      <tr>
        <td><strong>${esc(r.suite)}</strong></td>
        <td><span class="v50-pill ok">${esc(r.status)}</span></td>
        <td class="v50-mono">${esc((r.proofs_sha256 || r.stdout_sha256 || "").slice(0, 16))}…</td>
      </tr>`).join("");
  }

  async function init() {
    ["v50-f-delta", "v50-f-n", "v50-f-rho"].forEach((id) => {
      const x = el(id);
      if (x) x.addEventListener("input", updateFisher);
    });
    updateFisher();

    document.querySelectorAll(".v50-tab[data-lam]").forEach((btn) => {
      btn.addEventListener("click", () => renderFamily(btn.getAttribute("data-lam")));
    });

    try {
      const [v50, nano] = await Promise.all([
        fetch(BASE + "V42_V50_RESULTS.json").then((r) => r.json()),
        fetch(BASE + "V37_V50_NANODA_REPORT.json").then((r) => r.json()),
      ]);
      familiesData = v50.V42_V43.families;
      renderFamily("lambda_1p0");
      renderCosmology(v50.V47_Cosmology);
      renderPrograms(v50.V48_Fisher_Programs.programs);
      renderNanoda(nano);
    } catch (err) {
      const ebox = el("v50-error");
      if (ebox) {
        ebox.hidden = false;
        ebox.textContent = "Failed to load V50 data artifacts: " + err.message;
      }
    }
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
