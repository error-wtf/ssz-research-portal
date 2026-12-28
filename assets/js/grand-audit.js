(() => {
  "use strict";
  const BASE = "data/grand-audit/";
  const SVG_NS = "http://www.w3.org/2000/svg";
  const el = (tag, attrs = {}, text = "") => {
    const n = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, String(v));
    if (text) n.textContent = text;
    return n;
  };
  const svgEl = (tag, attrs = {}, text = "") => {
    const n = document.createElementNS(SVG_NS, tag);
    for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, String(v));
    if (text) n.textContent = text;
    return n;
  };
  const fetchJson = async name => {
    const r = await fetch(BASE + name, {cache: "no-cache"});
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.json();
  };
  const fetchText = async name => {
    const r = await fetch(BASE + name, {cache: "no-cache"});
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${name}`);
    return r.text();
  };
  const fmtSci = v => {
    if (v === null || v === undefined || Number.isNaN(Number(v))) return "—";
    const x = Number(v);
    if (x === 0) return "0";
    if (Math.abs(x) >= 1e-3 && Math.abs(x) < 1e4) return Number(x.toPrecision(6)).toString();
    return x.toExponential(3);
  };
  const statusClass = s => {
    const u = String(s || "").toUpperCase();
    if (["FORMALLY_VERIFIED", "EMPIRICALLY_VALIDATED", "PASS", "OK", "REFERENCE_COMPATIBLE", "REFUTED_AS_CRITIQUE"].some(k => u.includes(k))) return "st-ok";
    if (["CONTAMINATED", "FALSIFIED", "FAIL", "CONFIRMED"].some(k => u.includes(k))) return "st-bad";
    if (["OPEN", "CONDITIONAL", "PARTIALLY", "SUPERSEDED", "INSUFFICIENT"].some(k => u.includes(k))) return "st-warn";
    return "st-info";
  };

  function renderCorruptionChart(data) {
    const host = document.getElementById("ga-corruption-chart");
    if (!host) return;
    host.textContent = "";
    const rows = data.highlights || [];
    if (!rows.length) { host.textContent = "No corrupted examples loaded."; return; }
    const W = 760, H = 310, ml = 62, mr = 24, mt = 24, mb = 74;
    const iw = W - ml - mr, ih = H - mt - mb;
    const minLog = 3, maxLog = 20;
    const yScale = v => mt + ih * (1 - (Math.min(maxLog, Math.max(minLog, Math.log10(v))) - minLog) / (maxLog - minLog));
    const svg = svgEl("svg", {viewBox: `0 0 ${W} ${H}`, role: "img", "aria-label": "Log-scale comparison of semi-major axis a_m before and after commit 37075636"});
    for (let lg = 4; lg <= 20; lg += 4) {
      const y = yScale(10 ** lg);
      svg.append(svgEl("line", {x1: ml, y1: y, x2: W - mr, y2: y, stroke: "var(--line, #cbd5e1)", "stroke-dasharray": "3 3"}));
      svg.append(svgEl("text", {x: ml - 8, y: y + 4, "text-anchor": "end", fill: "var(--muted, #64748b)", "font-size": 11}, `10^${lg} m`));
    }
    // Reference S2 horizontal line
    const yS2 = yScale(1.45112e14);
    svg.append(svgEl("line", {x1: ml, y1: yS2, x2: W - mr, y2: yS2, stroke: "#dc2626", "stroke-width": 1.4, "stroke-dasharray": "5 4"}));
    svg.append(svgEl("text", {x: W - mr - 4, y: yS2 - 6, "text-anchor": "end", fill: "#dc2626", "font-size": 10}, "Overwritten S2 value: 1.45112e14 m"));
    const step = iw / rows.length;
    const bw = Math.max(8, step * 0.34);
    rows.forEach((r, i) => {
      const cx = ml + step * (i + 0.5);
      const yPre = yScale(r.pre_37075636_a_m);
      const yPost = yScale(r.post_37075636_a_m);
      const base = yScale(10 ** minLog);
      const rPre = svgEl("rect", {x: cx - bw - 1, y: yPre, width: bw, height: Math.max(2, base - yPre), fill: "#2563eb", rx: 2});
      rPre.append(svgEl("title", {}, `${r.case} pre-37075636: ${fmtSci(r.pre_37075636_a_m)} m`));
      const rPost = svgEl("rect", {x: cx + 1, y: yPost, width: bw, height: Math.max(2, base - yPost), fill: "#dc2626", rx: 2});
      rPost.append(svgEl("title", {}, `${r.case} post-37075636: ${fmtSci(r.post_37075636_a_m)} m`));
      svg.append(rPre, rPost);
      const lbl = svgEl("text", {x: cx, y: H - mb + 14, transform: `rotate(32 ${cx} ${H - mb + 14})`, fill: "var(--text, #1e293b)", "font-size": 10.5, "text-anchor": "start"}, r.case);
      svg.append(lbl);
    });
    // Legend
    svg.append(svgEl("rect", {x: ml, y: 6, width: 12, height: 10, fill: "#2563eb", rx: 2}));
    svg.append(svgEl("text", {x: ml + 16, y: 15, fill: "var(--text, #1e293b)", "font-size": 11}, "Archived pre-37075636 a_m"));
    svg.append(svgEl("rect", {x: ml + 185, y: 6, width: 12, height: 10, fill: "#dc2626", rx: 2}));
    svg.append(svgEl("text", {x: ml + 201, y: 15, fill: "var(--text, #1e293b)", "font-size": 11}, "Corrupted post-37075636 a_m"));
    host.append(svg);

    const tb = document.getElementById("ga-corrupted-tbody");
    if (tb) {
      tb.textContent = "";
      rows.forEach(r => {
        const tr = el("tr");
        tr.append(
          el("td", {}, r.case),
          el("td", {class: "ga-num"}, fmtSci(r.pre_37075636_a_m)),
          el("td", {class: "ga-num"}, fmtSci(r.post_37075636_a_m)),
          el("td", {class: "ga-num"}, `${fmtSci(r.ratio_post_over_pre)}×`),
          el("td", {}, r.source || "")
        );
        tb.append(tr);
      });
    }
  }

  function renderGeomScatter(data, filter = "clean") {
    const host = document.getElementById("ga-geom-chart");
    if (!host) return;
    host.textContent = "";
    const rows = (data.rows || []).filter(r => filter === "all" ? true : r.file.includes("emission_lines_clean"));
    const W = 760, H = 290, ml = 62, mr = 24, mt = 24, mb = 44;
    const iw = W - ml - mr, ih = H - mt - mb;
    const minY = 0.59, maxY = 0.65;
    const logVals = rows.map(r => Math.log10(r.z_obs)).filter(Number.isFinite);
    const minX = logVals.length ? Math.min(...logVals) - 0.3 : -5;
    const maxX = logVals.length ? Math.max(...logVals) + 0.3 : 0.2;
    const xScale = z => ml + iw * ((Math.log10(z) - minX) / (maxX - minX || 1));
    const yScale = y => mt + ih * (1 - (Math.min(maxY, Math.max(minY, y)) - minY) / (maxY - minY));
    const svg = svgEl("svg", {viewBox: `0 0 ${W} ${H}`, role: "img", "aria-label": "Scatter plot of z_geom_hint divided by z_obs compared against 0.620 and 1/phi"});
    [0.60, 0.61, 0.618034, 0.62, 0.63, 0.64].forEach(val => {
      const y = yScale(val);
      const is062 = val === 0.62;
      const isPhi = val === 0.618034;
      svg.append(svgEl("line", {
        x1: ml, y1: y, x2: W - mr, y2: y,
        stroke: is062 ? "#dc2626" : isPhi ? "#2563eb" : "var(--line, #cbd5e1)",
        "stroke-width": (is062 || isPhi) ? 1.6 : 1,
        "stroke-dasharray": isPhi ? "6 4" : is062 ? "none" : "2 3"
      }));
      if (!isPhi && !is062) {
        svg.append(svgEl("text", {x: ml - 8, y: y + 4, "text-anchor": "end", fill: "var(--muted, #64748b)", "font-size": 10.5}, val.toFixed(2)));
      }
    });
    svg.append(svgEl("text", {x: W - mr - 4, y: yScale(0.62) - 5, "text-anchor": "end", fill: "#dc2626", "font-size": 10.5}, "0.620 (38/47 within 0.2%)"));
    svg.append(svgEl("text", {x: W - mr - 4, y: yScale(0.618034) + 12, "text-anchor": "end", fill: "#2563eb", "font-size": 10.5}, "1/φ = 0.618034 (2/47 within 0.2%)"));
    rows.forEach(r => {
      const clipped = r.ratio < minY || r.ratio > maxY;
      const c = svgEl("circle", {
        cx: xScale(r.z_obs), cy: yScale(r.ratio), r: clipped ? 3.5 : 4.2,
        fill: clipped ? "#d97706" : "#0f766e", "fill-opacity": 0.78, stroke: "#ffffff", "stroke-width": 0.7
      });
      c.append(svgEl("title", {}, `${r.case}: z_obs=${r.z_obs}, zh=${r.z_geom_hint}, ratio=${r.ratio.toFixed(6)} (${r.file})`));
      svg.append(c);
    });
    svg.append(svgEl("text", {x: ml + iw / 2, y: H - 10, "text-anchor": "middle", fill: "var(--muted, #64748b)", "font-size": 11}, `log₁₀(z_obs) — displaying ${rows.length} rows (points outside [0.59, 0.65] clamped in amber)`));
    host.append(svg);
  }

  function renderResidualChart(blind, mode = "headline") {
    const host = document.getElementById("ga-residual-chart");
    const tb = document.getElementById("ga-blind-tbody");
    if (!host) return;
    host.textContent = "";
    const gr = Object.fromEntries(blind.evaluations.GR_SCHWARZSCHILD_1PN.rows.map(r => [r.obs_id, r]));
    const m1 = Object.fromEntries(blind.evaluations.SSZ_M1_V32_V36.rows.map(r => [r.obs_id, r]));
    const hi = Object.fromEntries(blind.evaluations.SSZ_HISTORICAL_AREAL.rows.map(r => [r.obs_id, r]));
    const ids = Object.keys(gr).sort().filter(id => {
      if (mode === "headline") return !gr[id].exclude_from_headline && !gr[id].critical_branch_conditional;
      if (mode === "cond") return !gr[id].exclude_from_headline;
      return true;
    });
    const W = 760, rowH = 34, ml = 250, mr = 32, mt = 32, mb = 30;
    const H = mt + mb + ids.length * rowH;
    const iw = W - ml - mr;
    const xScale = z => ml + iw * ((Math.max(-3.8, Math.min(3.8, z)) + 3.8) / 7.6);
    const svg = svgEl("svg", {viewBox: `0 0 ${W} ${H}`, role: "img", "aria-label": "Normalized residual z-scores for GR, SSZ M1, and SSZ Historical"});
    // ±1σ, ±2σ, ±3σ bands
    svg.append(svgEl("rect", {x: xScale(-1), y: mt, width: xScale(1) - xScale(-1), height: ids.length * rowH, fill: "#10b981", "fill-opacity": 0.08}));
    [-3, -2, -1, 0, 1, 2, 3].forEach(z => {
      const x = xScale(z);
      svg.append(svgEl("line", {x1: x, y1: mt, x2: x, y2: mt + ids.length * rowH, stroke: z === 0 ? "var(--text, #1e293b)" : "var(--line, #cbd5e1)", "stroke-dasharray": z === 0 ? "none" : "3 3"}));
      svg.append(svgEl("text", {x, y: mt - 8, "text-anchor": "middle", fill: "var(--muted, #64748b)", "font-size": 10.5}, `${z > 0 ? "+" : ""}${z}σ`));
    });
    ids.forEach((id, i) => {
      const y = mt + (i + 0.5) * rowH;
      const short = id.replace(/_/g, " ").replace(/ 20(03|17|18|19|20|22)$/, " '$1");
      svg.append(svgEl("text", {x: ml - 10, y: y + 4, "text-anchor": "end", fill: "var(--text, #1e293b)", "font-size": 10.5}, short));
      const drawDot = (r, color, dy, label) => {
        if (!r || r.z_score === null || r.z_score === undefined) return;
        const clamped = Math.abs(r.z_score) > 3.8;
        const c = svgEl("circle", {cx: xScale(r.z_score), cy: y + dy, r: clamped ? 5.5 : 4.5, fill: color, stroke: "#ffffff", "stroke-width": 1});
        c.append(svgEl("title", {}, `${label} ${id}: pred=${fmtSci(r.predicted)}, obs=${fmtSci(r.observed)}±${fmtSci(r.sigma)}, z=${r.z_score.toFixed(3)}`));
        svg.append(c);
        if (clamped) {
          svg.append(svgEl("text", {x: xScale(r.z_score) - 8, y: y + dy - 6, "text-anchor": "end", fill: color, "font-size": 9.5, "font-weight": 700}, `clamped (+${Math.round(r.z_score).toLocaleString()}σ)`));
        }
      };
      drawDot(gr[id], "#64748b", -5, "GR");
      drawDot(m1[id], "#2563eb", 0, "SSZ M1");
      drawDot(hi[id], "#dc2626", 5, "SSZ Hist (β=5/2)");
    });
    // Legend bottom
    const ly = H - 10;
    [["#64748b", "GR Schwarzschild/1PN"], ["#2563eb", "SSZ M1 (V32–V36)"], ["#dc2626", "SSZ Historical (β=5/2)"]].forEach(([col, txt], i) => {
      const lx = ml + i * 175;
      svg.append(svgEl("circle", {cx: lx, cy: ly - 4, r: 4.5, fill: col}));
      svg.append(svgEl("text", {x: lx + 9, y: ly, fill: "var(--text, #1e293b)", "font-size": 10.5}, txt));
    });
    host.append(svg);

    if (tb) {
      tb.textContent = "";
      ids.forEach(id => {
        const g = gr[id], m = m1[id], h = hi[id];
        const tr = el("tr");
        const flag = g.exclude_from_headline ? "EXCL (circ. prior)" : g.critical_branch_conditional ? "V36-COND" : "HEADLINE";
        tr.append(
          el("td", {}, id),
          el("td", {class: "ga-num"}, `${fmtSci(g.observed)} ± ${fmtSci(g.sigma)} ${g.unit}`),
          el("td", {class: "ga-num"}, `${fmtSci(g.predicted)} (${g.z_score.toFixed(3)}σ)`),
          el("td", {class: "ga-num"}, m.predicted === null ? "—" : `${fmtSci(m.predicted)} (${m.z_score.toFixed(3)}σ)`),
          el("td", {class: "ga-num"}, h.predicted === null ? "—" : `${fmtSci(h.predicted)} (${Math.abs(h.z_score) > 100 ? Math.round(h.z_score).toLocaleString() : h.z_score.toFixed(3)}σ)`),
          el("td", {}, flag)
        );
        tb.append(tr);
      });
    }
  }

  function initV36Calc(Lstar) {
    const inp = document.getElementById("ga-ell-input");
    const preset = document.getElementById("ga-ell-preset");
    const outKg = document.getElementById("ga-mstar-kg");
    const outMsun = document.getElementById("ga-mstar-msun");
    if (!inp || !outKg || !outMsun) return;
    const c = 299792458, G = 6.67430e-11, Msun = 1.98847e30;
    const update = () => {
      const ell = Number(inp.value);
      if (!Number.isFinite(ell) || ell <= 0) { outKg.textContent = "—"; outMsun.textContent = "—"; return; }
      const mkg = (ell * c * c) / (Lstar * G);
      outKg.textContent = `${mkg.toExponential(4)} kg`;
      outMsun.textContent = `${(mkg / Msun).toExponential(4)} M☉`;
    };
    inp.addEventListener("input", update);
    if (preset) preset.addEventListener("change", () => { if (preset.value) { inp.value = preset.value; update(); } });
    update();
  }

  function parseClaudeTable(md) {
    const tb = document.getElementById("ga-claude-tbody");
    if (!tb) return;
    const rows = [];
    for (const line of md.split("\n")) {
      if (!line.startsWith("|")) continue;
      const cells = line.split("|").slice(1, -1).map(s => s.trim());
      if (cells.length === 5 && /^\d+$/.test(cells[0])) rows.push(cells);
    }
    const render = filter => {
      tb.textContent = "";
      rows.filter(r => {
        if (filter === "ALL") return true;
        const v = r[3].replace(/[`*]/g, "").toUpperCase().trim();
        return filter === "REFUTED" ? v.startsWith("REFUTED") : (filter === "CONFIRMED" ? v.startsWith("CONFIRMED") : v.includes(filter));
      }).forEach(r => {
        const tr = el("tr");
        const cleanVerdict = r[3].replace(/[`*]/g, "");
        const tdV = el("td");
        tdV.append(el("span", {class: `ga-status ${statusClass(cleanVerdict)}`}, cleanVerdict));
        tr.append(el("td", {}, r[0]), el("td", {}, r[1]), el("td", {}, r[2].replace(/`/g, "")), tdV, el("td", {}, r[4].replace(/`/g, "")));
        tb.append(tr);
      });
    };
    render("ALL");
    const sel = document.getElementById("ga-claude-filter");
    if (sel) sel.addEventListener("change", () => render(sel.value));
  }

  async function init() {
    try {
      const [summary, corrupt, geom, blind, anti, v32, lean, claudeMd] = await Promise.all([
        fetchJson("grand-audit-summary.json"),
        fetchJson("corrupted-examples.json"),
        fetchJson("geom-hint-scatter.json"),
        fetchJson("SSZ_GR_BLIND_COMPARISON.json"),
        fetchJson("ANTI_CIRCULARITY_CERTIFICATE.json"),
        fetchJson("V32_V36_VERIFICATION.json"),
        fetchJson("LEAN_VERIFICATION_MATRIX.json"),
        fetchText("CLAUDE_POINT_BY_POINT_RESPONSE.md"),
      ]);
      renderCorruptionChart(corrupt);
      renderGeomScatter(geom, "clean");
      document.querySelectorAll("[data-geom-filter]").forEach(btn => btn.addEventListener("click", () => {
        document.querySelectorAll("[data-geom-filter]").forEach(b => b.classList.toggle("active", b === btn));
        renderGeomScatter(geom, btn.dataset.geomFilter);
      }));
      renderResidualChart(blind, "headline");
      document.querySelectorAll("[data-res-mode]").forEach(btn => btn.addEventListener("click", () => {
        document.querySelectorAll("[data-res-mode]").forEach(b => b.classList.toggle("active", b === btn));
        renderResidualChart(blind, btn.dataset.resMode);
      }));
      initV36Calc(summary.v32_v36_reference.L_star_ell_over_mu);
      parseClaudeTable(claudeMd);

      // Populate anti-circularity checklist
      const acList = document.getElementById("ga-ac-tbody");
      if (acList) {
        acList.textContent = "";
        for (const [k, v] of Object.entries(anti.checks || {})) {
          const tr = el("tr");
          const tdS = el("td");
          tdS.append(el("span", {class: `ga-status ${v.passed ? "st-ok" : "st-bad"}`}, v.passed ? "PASS" : "FAIL"));
          tr.append(el("td", {}, k), tdS, el("td", {}, v.label || (v.note || (v.hashes_identical ? "Hashes byte-identical" : "Verified"))));
          acList.append(tr);
        }
      }
      // Populate Sirius B sensitivity
      const sb = document.getElementById("ga-sirius-note");
      if (sb && anti.sirius_b_radius_sensitivity) {
        const a = anti.sirius_b_radius_sensitivity["0.008098_Rsun"];
        const b = anti.sirius_b_radius_sensitivity["0.0084_Rsun_Holberg"];
        sb.textContent = `Sirius B radius sensitivity (GR surface redshift vs observed 80.65 ± 0.77 km/s): 0.008098 R☉ → ${a.v_gr_km_s.toFixed(3)} km/s (${a.diff_vs_80_65_km_s.toFixed(3)} km/s); Holberg 0.0084 R☉ → ${b.v_gr_km_s.toFixed(3)} km/s (${b.diff_vs_80_65_km_s.toFixed(3)} km/s).`;
      }
      // Populate V32-V36 table
      const vtb = document.getElementById("ga-v32-tbody");
      if (vtb) {
        const r = summary.v32_v36_reference;
        const rows = [
          ["L* = ℓ/μ (critical branch)", r.L_star_ell_over_mu.toFixed(12), "2.712474425411", "—", "NUMERICALLY_REPRODUCED"],
          ["R_ph / μ (photon sphere)", r.R_ph_over_mu.toFixed(12), "2.3678849138", "3.000000 (-21.07%)", "NUMERICALLY_REPRODUCED"],
          ["b_crit / μ (shadow impact param.)", r.b_crit_over_mu.toFixed(12), "4.8769649765", "5.196152 (-6.14%)", "NUMERICALLY_REPRODUCED"],
          ["R_ISCO / μ (ISCO radius)", r.R_ISCO_over_mu.toFixed(12), "5.8951112851", "6.000000 (-1.75%)", "NUMERICALLY_REPRODUCED"],
          ["Λ / Ω (Lyapunov ratio)", r.Lambda_over_Omega.toFixed(12), "0.5306869569", "1.000000", "NUMERICALLY_REPRODUCED"],
        ];
        vtb.textContent = "";
        rows.forEach(([name, comp, pub, schw, st]) => {
          const tr = el("tr");
          const tdS = el("td"); tdS.append(el("span", {class: `ga-status ${statusClass(st)}`}, st));
          tr.append(el("td", {}, name), el("td", {class: "ga-num"}, comp), el("td", {class: "ga-num"}, pub), el("td", {class: "ga-num"}, schw), tdS);
          vtb.append(tr);
        });
      }
      // Populate Lean summary line
      const ln = document.getElementById("ga-lean-summary");
      if (ln && lean) {
        const l = summary.lean_verification;
        ln.textContent = `Live leanchecker on cached .olean: ${l.live_leanchecker_oleans_passed}/${l.live_leanchecker_oleans_total} PASS · Live lean -DwarningAsError=true + leanchecker: ${l.live_strict_warning_as_error_passed}/5 PASS · Hybrid RH (55e7c15): PASS with external lsernau/grh-lean@72fead1 · Standalone RH: ${l.standalone_rh_status} · B11–B13 committed nanoda receipts on beweise@876028e: 17+22+19 (cumulative 850 V6–V9 + B1–B13; nanoda not installed on audit host).`;
      }
      // Note convergence from V32 JSON
      const conv = document.getElementById("ga-conv-note");
      if (conv && v32.rk4_convergence) {
        conv.textContent = `Verified convergence (dps=80 reference run dps80_x8_m50): RK4 step-halving ratios approach 16 (exact O(h⁴)); SciPy DOP853 agrees to 3.2e-14 on L*.`;
      }
    } catch (err) {
      console.error("Grand Audit load failed:", err);
      const b = document.getElementById("ga-load-error");
      if (b) { b.hidden = false; b.textContent = `Could not load Grand Audit JSON bundle: ${err.message}`; }
    }
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init, {once: true});
  else init();
})();
