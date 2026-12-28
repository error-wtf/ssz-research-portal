/* V37-V47 Master Integration interactive explorer & data renderer */
(function () {
  "use strict";

  const BASE = "data/v37-master/";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  function setStatusPill(text, cls) {
    return `<span class="vm-pill ${cls}">${esc(text)}</span>`;
  }

  function updateV46Explorer() {
    const bInput = el("vm-slider-b");
    const dInput = el("vm-slider-d");
    if (!bInput || !dInput) return;
    const b = parseFloat(bInput.value);
    const d = parseFloat(dInput.value);
    el("vm-val-b").textContent = b.toFixed(2);
    el("vm-val-d").textContent = d.toFixed(2);

    const K = 1 + 6 * b * b;
    const M = 12 * b * d;
    const Hpar = 1 + 6 * b * b - 6 * d * d;
    const Hperp = 1 + 2 * b * b - 6 * d * d;
    const v38Par = Math.sqrt((1 + 6 * b * b) / (1 + 2 * b * b));
    const v39StatPerp = Math.sqrt((1 + 2 * b * b) / (1 + 6 * b * b));
    const hyperbolic = 6 * d * d < 1 + 2 * b * b;

    el("vm-out-hpar").textContent = Hpar.toFixed(3);
    el("vm-out-hperp").textContent = Hperp.toFixed(3);
    el("vm-out-v38").textContent = `${v38Par.toFixed(4)} c`;
    el("vm-out-v39stat").textContent = `${v39StatPerp.toFixed(4)} c`;

    const verdictEl = el("vm-out-verdict");
    if (!hyperbolic) {
      el("vm-out-uplus").textContent = "NON-HYP";
      verdictEl.className = "vm-pill bad";
      verdictEl.textContent = "OUTSIDE HYPERBOLICITY (6d² ≥ 1 + 2b²)";
    } else {
      const disc = M * M + K * Hpar;
      const uPlus = (M + Math.sqrt(Math.max(disc, 0))) / K;
      el("vm-out-uplus").textContent = `${uPlus.toFixed(4)} c`;
      if (d > 0 && d < 4 * b) {
        verdictEl.className = "vm-pill bad";
        verdictEl.textContent = "SUPERLUMINAL OBSTRUCTION (0 < d < 4b → u_+ > 1)";
      } else if (Math.abs(d) < 1e-9) {
        verdictEl.className = "vm-pill ok";
        verdictEl.textContent = "STATIC LIMIT: CAUSAL (u_+ = 1.000 c)";
      } else {
        verdictEl.className = "vm-pill info";
        verdictEl.textContent = "SUBLUMINAL FORWARD ROOT (check reverse u_-)";
      }
    }
    drawSpeedBar(v38Par, v39StatPerp, hyperbolic ? (M + Math.sqrt(Math.max(M * M + K * Hpar, 0))) / K : 0);
  }

  function drawSpeedBar(v38, v39Stat, v46Dyn) {
    const svg = el("vm-speed-svg");
    if (!svg) return;
    const maxV = Math.max(2.0, v38, v46Dyn) * 1.1;
    const scale = (v) => 170 + (Math.min(v, maxV) / maxV) * 340;
    const x1 = scale(1.0);
    svg.innerHTML = `
      <rect x="0" y="0" width="560" height="145" fill="transparent"/>
      <line x1="${x1.toFixed(1)}" y1="12" x2="${x1.toFixed(1)}" y2="122" stroke="currentColor" stroke-dasharray="4 3" opacity="0.65"/>
      <text x="${(x1 + 4).toFixed(1)}" y="22" font-size="11" fill="currentColor" opacity="0.85">c = 1.0</text>
      <text x="12" y="45" font-size="12" fill="currentColor">V38 static c_∥</text>
      <rect x="170" y="32" width="${Math.max(2, scale(v38) - 170).toFixed(1)}" height="18" rx="4" fill="#ef4444" opacity="0.82"/>
      <text x="${(scale(v38) + 6).toFixed(1)}" y="45" font-size="11" fill="currentColor">${v38.toFixed(3)}</text>
      <text x="12" y="79" font-size="12" fill="currentColor">V39 static c_⊥</text>
      <rect x="170" y="66" width="${Math.max(2, scale(v39Stat) - 170).toFixed(1)}" height="18" rx="4" fill="#22c55e" opacity="0.82"/>
      <text x="${(scale(v39Stat) + 6).toFixed(1)}" y="79" font-size="11" fill="currentColor">${v39Stat.toFixed(3)}</text>
      <text x="12" y="113" font-size="12" fill="currentColor">V39 dyn. u_+(b,d)</text>
      <rect x="170" y="100" width="${Math.max(2, scale(v46Dyn) - 170).toFixed(1)}" height="18" rx="4" fill="${v46Dyn > 1.0001 ? "#f97316" : "#3b82f6"}" opacity="0.88"/>
      <text x="${(scale(v46Dyn) + 6).toFixed(1)}" y="113" font-size="11" fill="currentColor">${v46Dyn > 0 ? v46Dyn.toFixed(3) : "non-hyp"}</text>
    `;
  }

  function renderV42Curve(rows, tp) {
    const svg = el("vm-v42-svg");
    const tbody = el("vm-v42-tbody");
    if (!rows || !tbody) return;
    tbody.innerHTML = rows.map((r) => `
      <tr>
        <td class="vm-num">${r.delta.toFixed(5)}</td>
        <td class="vm-num">${r.mu_over_a0.toFixed(6)}</td>
        <td class="vm-num">${r.Rs_over_a0.toFixed(6)}</td>
        <td class="vm-num">${r.compactness.toFixed(5)}</td>
        <td class="vm-num">${r.Fs_over_2rs.toFixed(4)}</td>
      </tr>`).join("");

    if (!svg) return;
    const W = 540, H = 220, padL = 52, padR = 20, padT = 18, padB = 34;
    const maxD = Math.max(...rows.map((r) => r.delta));
    const maxM = Math.max(...rows.map((r) => r.mu_over_a0)) * 1.12;
    const sx = (d) => padL + (d / maxD) * (W - padL - padR);
    const sy = (m) => H - padB - (m / maxM) * (H - padT - padB);
    const pts = rows.map((r) => `${sx(r.delta).toFixed(1)},${sy(r.mu_over_a0).toFixed(1)}`).join(" ");
    const tx = sx(tp.delta), ty = sy(tp.mu_over_a0);
    svg.innerHTML = `
      <line x1="${padL}" y1="${H - padB}" x2="${W - padR}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <line x1="${padL}" y1="${padT}" x2="${padL}" y2="${H - padB}" stroke="currentColor" opacity="0.4"/>
      <polyline points="${pts}" fill="none" stroke="#3b82f6" stroke-width="2.5"/>
      ${rows.map((r) => `<circle cx="${sx(r.delta).toFixed(1)}" cy="${sy(r.mu_over_a0).toFixed(1)}" r="3.2" fill="#3b82f6"/>`).join("")}
      <circle cx="${tx.toFixed(1)}" cy="${ty.toFixed(1)}" r="5.5" fill="#f59e0b" stroke="currentColor" stroke-width="1"/>
      <text x="${(tx - 62).toFixed(1)}" y="${(ty - 10).toFixed(1)}" font-size="11" fill="currentColor">δ⋆=${tp.delta.toFixed(4)}, μ⋆=${tp.mu_over_a0.toFixed(4)}</text>
      <text x="${W / 2 - 45}" y="${H - 8}" font-size="11" fill="currentColor">Central enthalpy δ = ln(1+2κn_c)</text>
      <text x="10" y="${padT + 8}" font-size="11" fill="currentColor">μ/a₀</text>
    `;
  }

  function renderGLS(stats, power) {
    const tbody = el("vm-gls-tbody");
    if (tbody && stats && stats.gls_sweep_results) {
      const nc = stats.gls_sweep_results.headline_non_conditional_7clusters_8obs.models;
      const ic = stats.gls_sweep_results.headline_incl_conditional_8clusters_10obs.models;
      tbody.innerHTML = nc.GR_SCHWARZSCHILD_1PN.map((g, i) => {
        const m = nc.SSZ_M1_V32_V36[i];
        const gc = ic.GR_SCHWARZSCHILD_1PN[i];
        const mc = ic.SSZ_M1_V32_V36[i];
        return `<tr>
          <td class="vm-num">${g.rho.toFixed(2)}</td>
          <td class="vm-num">${g.chi2_gls.toFixed(4)}</td>
          <td class="vm-num">${m.chi2_gls.toFixed(4)}</td>
          <td class="vm-num">${gc.chi2_gls.toFixed(4)}</td>
          <td class="vm-num">${mc.chi2_gls.toFixed(4)}</td>
          <td class="vm-num">${(mc.chi2_gls - gc.chi2_gls).toFixed(4)}</td>
        </tr>`;
      }).join("");
    }
    const pbody = el("vm-power-tbody");
    if (pbody && power && power.current_eht_sgra_power) {
      const gls = power.current_eht_sgra_power.GLS_combined_VLTI_KECK_by_rho || [];
      pbody.innerHTML = gls.map((row) => `
        <tr>
          <td class="vm-num">${row.rho.toFixed(2)}</td>
          <td class="vm-num">${row.sigma_combined.toFixed(4)}</td>
          <td class="vm-num">${(row["power_alpha_0.05_two_sided"] * 100).toFixed(2)}%</td>
        </tr>`).join("");
    }
  }

  function renderPatches(manifest) {
    const tbody = el("vm-patches-tbody");
    if (!tbody || !manifest || !manifest.repos) return;
    tbody.innerHTML = manifest.repos.map((r) => {
      const strata = r.strata_independent_review && r.strata_independent_review.reviewed
        ? setStatusPill("Strata reviewed ✓", "ok")
        : setStatusPill("codex-fixes ✓", "info");
      return `<tr>
        <td><strong>${esc(r.repository)}</strong><div class="vm-mono">${esc(r.remediation_head.slice(0, 10))}</div></td>
        <td>${setStatusPill("ARCHIVED (HTTP 403)", "warn")}</td>
        <td>${strata}</td>
        <td class="vm-mono">${esc(r.patch_sha256.slice(0, 14))}…</td>
        <td><a href="${BASE}${esc(r.patch_file)}" download>Download .patch</a></td>
      </tr>`;
    }).join("");
  }

  function renderNanoda(rep) {
    const tbody = el("vm-nanoda-tbody");
    if (!tbody || !rep || !rep.replays) return;
    tbody.innerHTML = rep.replays.map((r) => `
      <tr>
        <td><strong>${esc(r.suite)}</strong></td>
        <td>${setStatusPill(r.status, "ok")}</td>
        <td class="vm-mono">${esc((r.proofs_sha256 || r.stdout_sha256 || r.log_sha256 || "").slice(0, 16))}…</td>
      </tr>`).join("");
  }

  async function init() {
    const b = el("vm-slider-b"), d = el("vm-slider-d");
    if (b && d) {
      b.addEventListener("input", updateV46Explorer);
      d.addEventListener("input", updateV46Explorer);
      updateV46Explorer();
    }
    try {
      const [ver, stats, power, patches, nanoda] = await Promise.all([
        fetch(BASE + "V37_V47_VERIFICATION.json").then((r) => r.json()),
        fetch(BASE + "V37_CLUSTERED_STATS.json").then((r) => r.json()),
        fetch(BASE + "V37_POWER_ANALYSIS.json").then((r) => r.json()),
        fetch(BASE + "ARCHIVED_REMEDIATION_MANIFEST.json").then((r) => r.json()),
        fetch(BASE + "NANODA_LIVE_REPLAY_REPORT.json").then((r) => r.json()),
      ]);
      renderV42Curve(ver.V41_V42.family_log_h, ver.V41_V42.turning_point_log_h);
      renderGLS(stats, power);
      renderPatches(patches);
      renderNanoda(nanoda);
    } catch (err) {
      const errBox = el("vm-error");
      if (errBox) {
        errBox.hidden = false;
        errBox.textContent = "Failed to load V37-V47 data artifacts: " + err.message;
      }
    }
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
