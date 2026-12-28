/* Interactive explorers, data-driven charts & strictly standalone DAG for rh-casu-casu.html
 * (Independent Casu–Casu PTATG Programme: B1–B14 × PTATG I–XXXVIII × A11-DIRECT).
 * Zero import of Hybrid RH or grh-compact. Strictly CSP-safe.
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const el = (id) => document.getElementById(id);
  const esc = (s) =>
    String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const loadJson = async (path) => {
    const r = await fetch(path, { cache: "no-store" });
    if (!r.ok) throw new Error(`HTTP ${r.status} for ${path}`);
    return r.json();
  };

  function initPrimeTensorLab() {
    const svg = el("cc-tensor-svg");
    const out = el("cc-tensor-out");
    const checks = document.querySelectorAll(".cc-prime-cb");
    const tauIn = el("cc-tau-slider");
    const tauVal = el("cc-tau-val");
    if (!svg || !out || !checks.length || !tauIn) return;

    const render = () => {
      const primes = [...checks].filter((c) => c.checked).map((c) => Number(c.value));
      const tau = Number(tauIn.value);
      if (tauVal) tauVal.textContent = tau.toFixed(1);

      // Draw prime-torus phase wheel z_p = -p^{i*tau} (B10 counterexample angle vs origin z=1)
      const cx = 115, cy = 100, R = 68;
      let inner =
        `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="currentColor" stroke-opacity="0.32" stroke-width="1.3"/>` +
        `<line x1="${cx - R - 10}" y1="${cy}" x2="${cx + R + 10}" y2="${cy}" stroke="currentColor" stroke-opacity="0.2"/>` +
        `<line x1="${cx}" y1="${cy - R - 10}" x2="${cx}" y2="${cy + R + 10}" stroke="currentColor" stroke-opacity="0.2"/>` +
        `<circle cx="${cx + R}" cy="${cy}" r="5" fill="#ef4444"/>` +
        `<text x="${cx + R + 8}" y="${cy + 4}" font-size="10" font-weight="700" fill="#ef4444">z=1</text>`;
      const colors = { 2: "#38bdf8", 3: "#a78bfa", 5: "#f59e0b", 7: "#10b981" };
      primes.forEach((p, idx) => {
        const ang = Math.PI + tau * Math.log(p); // -p^{i*tau}
        const px = cx + R * Math.cos(ang);
        const py = cy - R * Math.sin(ang);
        const col = colors[p] || "#3b82f6";
        inner +=
          `<line x1="${cx}" y1="${cy}" x2="${px.toFixed(1)}" y2="${py.toFixed(1)}" stroke="${col}" stroke-width="1.6" stroke-opacity="0.8"/>` +
          `<circle cx="${px.toFixed(1)}" cy="${py.toFixed(1)}" r="4.5" fill="${col}"/>` +
          `<text x="${(cx + (R + 15) * Math.cos(ang)).toFixed(1)}" y="${(cy - (R + 15) * Math.sin(ang) + 3.5).toFixed(1)}" font-size="9.5" text-anchor="middle" fill="${col}">p=${p}</text>`;
        // Right side: local triad bars (1, -1/p, 1/p^2)
        const baseX = 270, rowY = 34 + idx * 40;
        const triad = [
          { j: 0, v: 1, label: "+1" },
          { j: 1, v: -1 / p, label: `−1/${p}` },
          { j: 2, v: 1 / (p * p), label: `+1/${p * p}` },
        ];
        inner += `<text x="${baseX - 10}" y="${rowY + 12}" font-size="11" font-weight="700" text-anchor="end" fill="${col}">p=${p}</text>`;
        triad.forEach((tr, k) => {
          const tx = baseX + k * 98;
          const bw = Math.abs(tr.v) * 62;
          const fill = tr.v >= 0 ? col : "#ef4444";
          inner +=
            `<rect x="${tx}" y="${rowY + 3}" width="${Math.max(4, bw).toFixed(1)}" height="12" rx="3" fill="${fill}" fill-opacity="0.85"/>` +
            `<text x="${(tx + Math.max(4, bw) + 5).toFixed(1)}" y="${rowY + 12.5}" font-size="9.8" fill="currentColor" opacity="0.88">${tr.label}</text>`;
        });
      });
      inner += `<text x="${cx}" y="190" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.72">B10 phases z*ₚ = −p^(iτ) vs. origin z=1</text>`;
      inner += `<text x="415" y="190" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.72">Local triad weights (1, −p⁻¹, p⁻²) — coupled by D_Cₓ(n)</text>`;
      svg.innerHTML = inner;

      const dim = Math.pow(3, primes.length);
      const qMax = primes.reduce((acc, p) => acc * p * p, 1);
      out.innerHTML =
        `Selected <code>P = {${primes.join(", ") || "∅"}}</code> · ` +
        `Tensor dimension <code>3<sup>|P|</sup> = ${dim}</code> · ` +
        `Max local factor <code>q_max = ${qMax.toLocaleString("en-US")}</code> · ` +
        `Alternating sign <code>(−1)<sup>|j|</sup></code> (<code>D<sub><b>C</b><sub>X</sub></sub></code> remains coupled — not an uncoupled Euler product).`;
    };

    checks.forEach((c) => c.addEventListener("change", render));
    tauIn.addEventListener("input", render);
    render();
  }

  function initVolterraCompressionLab() {
    const nIn = el("cc-n-slider");
    const nVal = el("cc-n-val");
    const out = el("cc-volterra-out");
    const svg = el("cc-volterra-svg");
    if (!nIn || !nVal || !out || !svg) return;

    const render = () => {
      const nMax = Number(nIn.value);
      const dt = Math.log(1 + 1 / nMax);
      const env = 1 / nMax;
      nVal.textContent = String(nMax);
      out.innerHTML =
        `At <code>n = ${nMax}</code>: <code>t<sub>n</sub> = ln(${nMax}) = ${Math.log(nMax).toFixed(4)}</code> · ` +
        `<code>Δt<sub>n</sub> = ln(1 + 1/n) = ${dt.toFixed(6)}</code> · ` +
        `<code>e<sup>−t<sub>n</sub></sup> = 1/n = ${env.toFixed(6)}</code> · ` +
        `Ratio <code>Δt<sub>n</sub> / (1/n) = ${(dt / env).toFixed(5)} → 1</code>.`;

      // Draw causal kernel k(t) = e^{-t} * 1_{floor(e^t) odd} on [0, ln(nMax)]
      const W = 580, H = 150, PL = 46, PR = 18, PT = 16, PB = 34;
      const pw = W - PL - PR, ph = H - PT - PB;
      const tMax = Math.max(Math.log(nMax), 0.7);
      const sx = (t) => PL + (t / tMax) * pw;
      const sy = (y) => PT + (1 - y) * ph;

      let inner =
        `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.38"/>` +
        `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.38"/>`;
      // Odd parity active intervals [ln(2j+1), ln(2j+2)]
      for (let n = 1; n < nMax; n += 2) {
        const t0 = Math.log(n), t1 = Math.min(Math.log(n + 1), tMax);
        const y0 = Math.exp(-t0), y1 = Math.exp(-t1);
        const path =
          `M${sx(t0).toFixed(1)},${sy(0).toFixed(1)} ` +
          `L${sx(t0).toFixed(1)},${sy(y0).toFixed(1)} ` +
          `L${sx(t1).toFixed(1)},${sy(y1).toFixed(1)} ` +
          `L${sx(t1).toFixed(1)},${sy(0).toFixed(1)} Z`;
        inner += `<path d="${path}" fill="#3b82f6" fill-opacity="0.36" stroke="#3b82f6" stroke-width="1"/>`;
      }
      // Envelope e^{-t}
      const pts = [];
      for (let i = 0; i <= 80; i++) {
        const t = (tMax * i) / 80;
        pts.push(`${sx(t).toFixed(1)},${sy(Math.exp(-t)).toFixed(1)}`);
      }
      inner += `<polyline fill="none" stroke="#f59e0b" stroke-width="1.6" stroke-dasharray="4 3" points="${pts.join(" ")}"/>`;
      inner += `<text x="${PL - 6}" y="${sy(1) + 4}" font-size="9.5" text-anchor="end" fill="currentColor" opacity="0.72">1</text>`;
      inner += `<text x="${PL - 6}" y="${sy(0) + 3}" font-size="9.5" text-anchor="end" fill="currentColor" opacity="0.72">0</text>`;
      inner += `<text x="${(PL + W - PR) / 2}" y="${H - 9}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.78">t ∈ [0, ln ${nMax}] · blue: k(t) = e⁻ᵗ·1_{⌊eᵗ⌋ odd} · dashed amber: envelope e⁻ᵗ</text>`;
      svg.innerHTML = inner;
    };
    nIn.addEventListener("input", render);
    render();
  }

  function initScaleParityLab() {
    const sigIn = el("cc-sigma-slider");
    const sigVal = el("cc-sigma-val");
    const out = el("cc-scale-out");
    const svg = el("cc-scale-svg");
    if (!sigIn || !sigVal || !out || !svg) return;

    const render = () => {
      const sigma = Number(sigIn.value);
      const beta = 0.70;
      const upper = Math.max(0, 1 - sigma);
      const lower = Math.max(0, beta - sigma);
      sigVal.textContent = sigma.toFixed(2);
      out.innerHTML =
        `<code>σ = ${sigma.toFixed(2)}</code> · ` +
        `Unconditional upper exponent <code>1 − σ = ${upper.toFixed(2)}</code> · ` +
        `Illustrative off-axis lower exponent (<code>β = 0.70</code>, none claimed) <code>β − σ = ${lower.toFixed(2)}</code> · ` +
        `Parity IBP exterior rate improves unconditionally from <code>e<sup>−${sigma.toFixed(2)}Δ</sup></code> to <code>e<sup>−${(sigma + 1).toFixed(2)}Δ</sup></code> (<code>+1</code> gain).`;

      const bars = [
        { label: "Uncond. upper (1 − σ)", val: upper, color: "#f59e0b" },
        { label: "Hyp. lower (β − σ, β=0.70)", val: lower, color: "#ef4444" },
        { label: "Target producer (δ → 0)", val: 0.008, color: "#10b981", disp: "0.000" },
      ];
      const W = 560, H = 136, PL = 195, PR = 62, rowH = 29;
      let inner = `<line x1="${PL}" y1="12" x2="${PL}" y2="${12 + bars.length * rowH + 6}" stroke="currentColor" stroke-opacity="0.35"/>`;
      bars.forEach((b, i) => {
        const y = 18 + i * rowH;
        const bw = (b.val / 0.55) * (W - PL - PR);
        inner +=
          `<text x="${PL - 8}" y="${y + 13}" font-size="10.5" text-anchor="end" fill="currentColor" opacity="0.88">${b.label}</text>` +
          `<rect x="${PL}" y="${y}" width="${Math.max(3, bw).toFixed(1)}" height="17" rx="4" fill="${b.color}" fill-opacity="0.88"/>` +
          `<text x="${(PL + Math.max(3, bw) + 8).toFixed(1)}" y="${y + 12.5}" font-size="10.5" font-weight="600" fill="${b.color}">${b.disp || b.val.toFixed(3)}</text>`;
      });
      inner += `<text x="${(PL + W - PR) / 2}" y="${H - 5}" font-size="9.8" text-anchor="middle" fill="currentColor" opacity="0.72">Exponent α in e^(α U) · σ = 1 closes unconditionally via M(x) = o(x)</text>`;
      svg.innerHTML = inner;
    };
    sigIn.addEventListener("input", render);
    render();
  }

  function initStandaloneDag() {
    const svg = el("cc-dag-svg");
    const detail = el("cc-dag-detail");
    if (!svg || !detail) return;

    const nodes = [
      { id: "b10", x: 14, y: 18, w: 136, h: 46, label: "B10 Prime Torus", sub: "Parseval / z*ₚ=-p^{iτ}", kind: "casu",
        src: "beweise@4db0b5a: docs/rh-green-v11-b10/",
        desc: "Exact tensor energy ∫_{T^P} |F_X|² dz = ∑ (μ²/n²) W² and higher directed moments; explicit counterexample rules out Haar-only bounds at z=1." },
      { id: "b13", x: 14, y: 78, w: 136, h: 46, label: "B11–B13 Sectors", sub: "|K|≤129h³/192 · D,Q", kind: "casu",
        src: "beweise@4db0b5a: docs/rh-green-v11-b13/ (19 thm.)",
        desc: "Cubic smooth-kernel bound and removal of short factors (≤D) and rational directions (≤Q). Exact (1,2,3,4,3,2,1) algebraic bridge to A11." },
      { id: "b14", x: 14, y: 138, w: 136, h: 46, label: "B14 Scale Transfer", sub: "E_{1/2} ↔ E_{1/2+δ}", kind: "casu",
        src: "beweise@4db0b5a: docs/rh-green-v11-b14/",
        desc: "Proves equivalence of uniform E_{1/2+δ}(N) bounds and subpower critical bounds E_{1/2}(N) ≤ C_η N^η while keeping both cutoffs." },
      { id: "ptatg", x: 180, y: 18, w: 150, h: 46, label: "PTATG I–XXXVIII", sub: "k*g=h · +1 parity", kind: "casu",
        src: "ptatg-xxxiv-xxxviii.html (frozen, no XXXIX+)",
        desc: "Coprime reduction, causal measure a*m = δ₀−δ_{ln 2}, exact Volterra k*g=h, renewal r=0.728647, parity +1 gain, source 1−2^{1−ρ}≠0, σ=1 decay." },
      { id: "liouv", x: 180, y: 78, w: 150, h: 46, label: "Liouville Lattice", sub: "⊗(1,−p⁻¹,p⁻²) · 19 thm.", kind: "casu",
        src: "data/ptatg-unified/PTATGLiouvilleParityTensor.lean (Dual-Nanoda)",
        desc: "Exact μ(d)μ(e)=μ(d)²μ(e)²λ(de), D_{C_X}(p³m)=0, coupled prime-tensor triads, and complete monotonicity |S_X| ≤ L_Q ≤ L_P ≤ L_0." },
      { id: "vaug", x: 180, y: 138, w: 150, h: 46, label: "A11 Vaughan", sub: "Var=3 · 12√C X^{-½+ε}", kind: "casu",
        src: "PTATGUnconditionalArithmeticProducer.lean",
        desc: "Exact Vaughan double-sum for A=6/5, B=3/2, C=15/8, R=5/4; tightens |K_*(h)| ≤ 3h; bounds short + rational remainders explicitly." },
      { id: "open", x: 365, y: 78, w: 154, h: 46, label: "SINGLE OPEN STEP", sub: "S_X ≤ C′_ε X^{-½+ε}", kind: "open",
        src: "hprod (STRICTLY OPEN — zero external prime-error import)",
        desc: "Unconditional upper bound on the coupled signed core sum S_X (equivalently elemT X ≥ −C_ε X^{-1/2+ε}). Only remaining obligation." },
      { id: "a11", x: 552, y: 46, w: 150, h: 46, label: "A11-DIRECT", sub: "elem_producer → RH", kind: "mathlib",
        src: "beweise@4db0b5a: RH_A11/A11DirectClosure.lean",
        desc: "Compiled Landau–Mellin–Zeta consumer reducing Mathlib's RiemannHypothesis exclusively to hprod. Zero Hybrid/grh-compact imports." },
      { id: "nohyb", x: 552, y: 120, w: 150, h: 46, label: "NO HYBRID IMPORT", sub: "55e7c15 excluded", kind: "excl",
        src: "Verified: 0 RH-equivalent imports across 71 Lean modules",
        desc: "HybridB4.hybrid_riemannHypothesis and eventually_primeError_le_rpow are strictly excluded from the standalone Casu–Casu proof path." },
    ];
    const edges = [
      ["b10", "liouv"], ["b13", "vaug"], ["b14", "ptatg"],
      ["ptatg", "open"], ["liouv", "open"], ["vaug", "open"], ["open", "a11"],
    ];
    const byId = Object.fromEntries(nodes.map((n) => [n.id, n]));
    const colorMap = { casu: "#3b82f6", open: "#ef4444", mathlib: "#10b981", excl: "#64748b" };

    let html = `<defs><marker id="ccArr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0,1 L9,5 L0,9 z" fill="currentColor" opacity="0.55"/></marker></defs>`;
    edges.forEach(([a, b]) => {
      const na = byId[a], nb = byId[b];
      const x1 = na.x + na.w, y1 = na.y + na.h / 2;
      const x2 = nb.x, y2 = nb.y + nb.h / 2;
      const mx = (x1 + x2) / 2;
      html += `<path d="M${x1},${y1} C${mx},${y1} ${mx},${y2} ${x2},${y2}" fill="none" stroke="currentColor" stroke-opacity="0.44" stroke-width="1.5" marker-end="url(#ccArr)"/>`;
    });
    nodes.forEach((n) => {
      const c = colorMap[n.kind];
      const dash = n.kind === "excl" || n.kind === "open" ? ' stroke-dasharray="4 3"' : "";
      html +=
        `<g class="rh-dag-node" data-nid="${n.id}" tabindex="0" role="button" aria-label="${esc(n.label)}">` +
        `<rect x="${n.x}" y="${n.y}" width="${n.w}" height="${n.h}" rx="8" fill="${c}" fill-opacity="0.12" stroke="${c}" stroke-width="1.5"${dash}/>` +
        `<text x="${n.x + n.w / 2}" y="${n.y + 19}" font-size="10.8" font-weight="700" text-anchor="middle" fill="currentColor">${esc(n.label)}</text>` +
        `<text x="${n.x + n.w / 2}" y="${n.y + 34}" font-size="9" text-anchor="middle" fill="currentColor" opacity="0.78">${esc(n.sub)}</text>` +
        `</g>`;
    });
    svg.innerHTML = html;

    const show = (id) => {
      const n = byId[id];
      if (!n) return;
      svg.querySelectorAll(".rh-dag-node").forEach((g) => g.classList.toggle("selected", g.dataset.nid === id));
      const pill = n.kind === "open" ? "bad" : n.kind === "mathlib" ? "ok" : n.kind === "excl" ? "" : "info";
      const tag = n.kind === "open" ? "STRICTLY OPEN" : n.kind === "mathlib" ? "Formalized Consumer" : n.kind === "excl" ? "Excluded" : "Casu–Casu Verified";
      detail.innerHTML =
        `<strong>${esc(n.label)}</strong> · <span class="v56-pill ${pill}">${esc(tag)}</span><br>` +
        `<code>${esc(n.src)}</code> — ${esc(n.desc)}`;
    };
    svg.querySelectorAll(".rh-dag-node").forEach((g) => {
      g.addEventListener("click", () => show(g.dataset.nid));
      g.addEventListener("keydown", (e) => {
        if (e.key === "Enter" || e.key === " ") { e.preventDefault(); show(g.dataset.nid); }
      });
    });
    show("open");
  }

  async function initDataPanels() {
    if (el("cc-tower-svg")) {
      try {
        const lt = await loadJson("data/ptatg-unified/PTATG_LIOUVILLE_PARITY_TENSOR_RESULTS.json");
        const tower = lt.monotonicity_tower;
        const rows = tower.rows;
        if (el("cc-liouville-tbody")) {
          el("cc-liouville-tbody").innerHTML = lt.X_checks
            .map(
              (r) =>
                `<tr><td class="v56-num">${r.X.toLocaleString("en-US")}</td>` +
                `<td class="v56-num">${r.core_pairs.toLocaleString("en-US")}</td>` +
                `<td class="v56-num">${r.distinct_n.toLocaleString("en-US")}</td>` +
                `<td class="v56-num">${r.group_p2.core_count.toLocaleString("en-US")}</td>` +
                `<td class="v56-num">${r.abs_S_X.toFixed(6)}</td>` +
                `<td class="v56-num">${r.L0_original.toFixed(6)}</td>` +
                `<td class="v56-num">${r.group_p2.majorant_L.toFixed(6)} <small>(${r.group_p2.reduction_pct_vs_L0.toFixed(1)}%)</small></td>` +
                `<td class="v56-num">${r.group_p2357.majorant_L.toFixed(6)} <small>(${r.group_p2357.reduction_pct_vs_L0.toFixed(1)}%)</small></td>` +
                `<td class="v56-num"><strong>${tower.rows.find((t) => t.X === r.X).P_D.L.toFixed(6)}</strong> <small>(${tower.rows.find((t) => t.X === r.X).P_D.reduction_pct.toFixed(1)}%)</small></td></tr>`
            )
            .join("");
        }
        const W = 600, H = 220, PL = 52, PR = 20, PT = 36, PB = 42;
        const pw = W - PL - PR, ph = H - PT - PB;
        const logMinX = Math.log10(100), logMaxX = Math.log10(200000);
        const logMinY = -3.0, logMaxY = -0.4;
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
        [0.001, 0.003, 0.01, 0.03, 0.1, 0.3].forEach((yv) => {
          const yy = sy(yv);
          out += `<line x1="${PL}" y1="${yy.toFixed(1)}" x2="${W - PR}" y2="${yy.toFixed(1)}" stroke="currentColor" stroke-opacity="0.14"/>`;
          out += `<text x="${PL - 6}" y="${(yy + 3.5).toFixed(1)}" font-size="9.5" text-anchor="end" fill="currentColor" opacity="0.72">${yv}</text>`;
        });
        out += `<line x1="${PL}" y1="${PT}" x2="${PL}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.4"/>`;
        out += `<line x1="${PL}" y1="${H - PB}" x2="${W - PR}" y2="${H - PB}" stroke="currentColor" stroke-opacity="0.4"/>`;
        rows.forEach((r) => {
          const xx = sx(r.X);
          out += `<text x="${xx.toFixed(1)}" y="${H - PB + 14}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.75">${r.X >= 1000 ? r.X / 1000 + "k" : r.X}</text>`;
        });
        out += `<text x="${(PL + W - PR) / 2}" y="${H - 10}" font-size="10.2" text-anchor="middle" fill="currentColor" opacity="0.82">X (log scale) · |SX| ≤ LD(X) ≤ L2,3,5(X) ≤ L2,3(X) ≤ L2(X) ≤ L0(X) (numerical illustration, not an asymptotic proof)</text>`;
        series.forEach((s, i) => {
          const lx = PL + i * 88;
          out += `<line x1="${lx}" y1="16" x2="${lx + 16}" y2="16" stroke="${s.color}" stroke-width="2.2" ${s.dash ? `stroke-dasharray="${s.dash}"` : ""}/>`;
          out += `<text x="${lx + 20}" y="19.5" font-size="10" font-weight="600" fill="${s.color}">${s.name}</text>`;
        });
        series.forEach((s) => {
          const pts = rows.map((r) => `${sx(r.X).toFixed(1)},${sy(s.get(r)).toFixed(1)}`).join(" ");
          out += `<polyline fill="none" stroke="${s.color}" stroke-width="2" ${s.dash ? `stroke-dasharray="${s.dash}"` : ""} points="${pts}"/>`;
          rows.forEach((r) => {
            out += `<circle cx="${sx(r.X).toFixed(1)}" cy="${sy(s.get(r)).toFixed(1)}" r="2.7" fill="${s.color}"/>`;
          });
        });
        el("cc-tower-svg").innerHTML = out;
      } catch (e) {
        if (el("cc-liouville-tbody")) {
          el("cc-liouville-tbody").innerHTML = `<tr><td colspan="9">Load error: ${esc(e.message)}</td></tr>`;
        }
      }
    }


    if (el("cc-pp-tbody") && el("cc-pp-svg")) {
      try {
        const cm = await loadJson("data/ptatg-unified/PTATG_COUPLED_PAIR_MELLIN_RESULTS.json");
        const rows = cm.prime_pair_scan;
        const I_C = cm.mellin_50dps.I_C_float;
        const I_top = cm.mellin_50dps.I_top_float;
        el("cc-pp-tbody").innerHTML =
          rows
            .map(
              (r) =>
                `<tr><td class="v56-num">${r.X.toLocaleString("en-US")}</td>` +
                `<td class="v56-num">${r.H.toLocaleString("en-US")}</td>` +
                `<td class="v56-num">${r.D}</td>` +
                `<td class="v56-num">${r.lnH2_S_PP.toFixed(6)}</td>` +
                `<td class="v56-num">${r.lnH2_S_PP_top.toFixed(6)}</td>` +
                `<td class="v56-num">${r.lnH2_S_PP_lower.toFixed(6)}</td>` +
                `<td class="v56-num">${r.IH_lower_bound_on_LD.toFixed(6)}</td></tr>`
            )
            .join("") +
          `<tr><td colspan="3"><strong>Analytical Mellin limit</strong></td>` +
          `<td class="v56-num"><strong>${I_C.toFixed(6)}</strong></td>` +
          `<td class="v56-num"><strong>${I_top.toFixed(6)}</strong></td>` +
          `<td class="v56-num"><strong>${cm.mellin_50dps.I_lower_float.toFixed(6)}</strong></td>` +
          `<td class="v56-num">c / (ln X)²</td></tr>`;

        const W = 600, H = 198, PL = 52, PR = 20, PT = 34, PB = 38;
        const pw = W - PL - PR, ph = H - PT - PB;
        const logMinX = Math.log10(10000), logMaxX = Math.log10(10000000);
        const yMin = -0.042, yMax = 0.062;
        const sx = (x) => PL + ((Math.log10(x) - logMinX) / (logMaxX - logMinX)) * pw;
        const sy = (y) => PT + ((yMax - y) / (yMax - yMin)) * ph;
        let out = "";
        [-0.04, -0.02, 0, 0.02, 0.04, 0.06].forEach((yv) => {
          const yy = sy(yv);
          out += `<line x1="${PL}" y1="${yy.toFixed(1)}" x2="${W - PR}" y2="${yy.toFixed(1)}" stroke="currentColor" stroke-opacity="${yv === 0 ? "0.35" : "0.14"}"/>`;
          out += `<text x="${PL - 6}" y="${(yy + 3.5).toFixed(1)}" font-size="9.5" text-anchor="end" fill="currentColor" opacity="0.72">${yv.toFixed(2)}</text>`;
        });
        // Dashed analytical limits
        out += `<line x1="${PL}" y1="${sy(I_C).toFixed(1)}" x2="${W - PR}" y2="${sy(I_C).toFixed(1)}" stroke="#3b82f6" stroke-width="1.4" stroke-dasharray="5 3"/>`;
        out += `<line x1="${PL}" y1="${sy(I_top).toFixed(1)}" x2="${W - PR}" y2="${sy(I_top).toFixed(1)}" stroke="#10b981" stroke-width="1.4" stroke-dasharray="5 3"/>`;
        out += `<line x1="${PL}" y1="${sy(cm.mellin_50dps.I_lower_float).toFixed(1)}" x2="${W - PR}" y2="${sy(cm.mellin_50dps.I_lower_float).toFixed(1)}" stroke="#f59e0b" stroke-width="1.4" stroke-dasharray="5 3"/>`;
        const series = [
          { name: "Top band (I_top)", color: "#10b981", get: (r) => r.lnH2_S_PP_top },
          { name: "Total S_PP (I_C)", color: "#3b82f6", get: (r) => r.lnH2_S_PP },
          { name: "Lower band (I_low)", color: "#f59e0b", get: (r) => r.lnH2_S_PP_lower },
        ];
        series.forEach((s, i) => {
          const lx = PL + i * 168;
          out += `<line x1="${lx}" y1="15" x2="${lx + 18}" y2="15" stroke="${s.color}" stroke-width="2.2"/>`;
          out += `<text x="${lx + 22}" y="18.5" font-size="10" font-weight="600" fill="${s.color}">${s.name}</text>`;
          const pts = rows.map((r) => `${sx(r.X).toFixed(1)},${sy(s.get(r)).toFixed(1)}`).join(" ");
          out += `<polyline fill="none" stroke="${s.color}" stroke-width="2" points="${pts}"/>`;
          rows.forEach((r) => {
            out += `<circle cx="${sx(r.X).toFixed(1)}" cy="${sy(s.get(r)).toFixed(1)}" r="3" fill="${s.color}"/>`;
          });
        });
        rows.forEach((r) => {
          const lbl = r.X >= 1000000 ? (r.X / 1000000) + "M" : (r.X / 1000) + "k";
          out += `<text x="${sx(r.X).toFixed(1)}" y="${H - PB + 14}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.75">${lbl}</text>`;
        });
        out += `<text x="${(PL + W - PR) / 2}" y="${H - 8}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.78">X (log scale) · dashed lines: exact Mellin limits I_top=0.0498, I_C=0.0176, I_lower=−0.0322</text>`;
        el("cc-pp-svg").innerHTML = out;
      } catch (e) {
        el("cc-pp-tbody").innerHTML = `<tr><td colspan="7">Load error: ${esc(e.message)}</td></tr>`;
      }
    }

    if (el("cc-audit-box")) {
      try {
        const audit = await loadJson("data/theorem-audit/SEMANTIC_THEOREM_AUDIT_186.json");
        const c = audit.class_counts_total;
        el("cc-audit-box").innerHTML =
          `<strong>Portal Dual-Nanoda Verification &amp; A–F Anti-Inflation Audit:</strong> ` +
          `<strong>${audit.total_modules}</strong> Lean 4.35.0-rc4 modules · <strong>${audit.total_theorems}</strong> theorems · ` +
          `<code>A=${c.A} · B=${c.B} · C=${c.C} · D=${c.D} · E=${c.E} · F=${c.F}</code> · ` +
          `RH-equivalent external imports: <strong>${audit.rh_equivalent_imports_found.length}</strong>.`;
      } catch (e) {
        el("cc-audit-box").textContent = "Audit load error: " + e.message;
      }
    }
  }


  function initLittlewoodPerronLab() {
    const bcSvg = el("cc-bc-svg");
    const prSvg = el("cc-perron-svg");
    if (!bcSvg || !prSvg) return;

    const aIn = el("cc-lp-a");
    const tIn = el("cc-lp-t");
    const yIn = el("cc-lp-y");
    const TIn = el("cc-lp-T");
    const playBtn = el("cc-lp-play");
    let animOn = true;
    let phase = 0.0;
    let rafId = null;

    function getState() {
      const a = parseFloat(aIn.value);
      const t = parseFloat(tIn.value);
      let y = parseFloat(yIn.value);
      if (Math.abs(y - 1.0) < 0.04) y = y >= 1.0 ? 1.05 : 0.95;
      const T = parseFloat(TIn.value);
      return { a, t, y, T };
    }

    function drawDisks(st) {
      const { a, t } = st;
      const r0 = 0.5, r1 = 1.5 - a, r2 = 1.5 - a / 2, r3 = 1.5 - a / 4;
      const theta = Math.log(r1 / r0) / Math.log(r2 / r0);
      const reLog = Math.log(3 * t + 10.5);
      const W = 460, H = 260;
      const cx = 290, cy = 112, S = 74;
      const sx = (re) => cx + (re - 2.0) * S;
      const sy = (im) => cy - (im - t) * S;

      let out = "";
      out += `<rect x="${sx(0.5).toFixed(1)}" y="14" width="${(W - 14 - sx(0.5)).toFixed(1)}" height="${H - 36}" fill="#22c55e" fill-opacity="0.08"/>`;
      out += `<line x1="${sx(0.5).toFixed(1)}" y1="14" x2="${sx(0.5).toFixed(1)}" y2="${H - 22}" stroke="#ef4444" stroke-width="1.6" stroke-dasharray="4 3"/>`;
      out += `<text x="${(sx(0.5) - 6).toFixed(1)}" y="${H - 30}" font-size="9.5" text-anchor="end" fill="#ef4444" font-weight="700">Re s = ½</text>`;
      out += `<line x1="16" y1="${cy}" x2="${W - 14}" y2="${cy}" stroke="currentColor" opacity="0.22"/>`;
      out += `<line x1="${sx(1.0).toFixed(1)}" y1="14" x2="${sx(1.0).toFixed(1)}" y2="${H - 22}" stroke="currentColor" opacity="0.16" stroke-dasharray="2 3"/>`;
      out += `<text x="${sx(1.0).toFixed(1)}" y="${H - 8}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.7">1</text>`;
      out += `<text x="${sx(2.0).toFixed(1)}" y="${H - 8}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.7">2</text>`;
      out += `<text x="${sx(0.5).toFixed(1)}" y="${H - 8}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.7">0.5</text>`;

      const rings = [
        { r: r3, col: "#f59e0b", lbl: "r₃", op: 0.08, dash: "5 3", lx: cx + r3 * S + 6, ly: cy - 22 },
        { r: r2, col: "#a855f7", lbl: "r₂", op: 0.10, dash: "", lx: cx + r2 * S + 6, ly: cy + 2 },
        { r: r1, col: "#3b82f6", lbl: "r₁", op: 0.12, dash: "", lx: cx + r1 * S + 6, ly: cy + 26 },
        { r: r0, col: "#10b981", lbl: "r₀", op: 0.18, dash: "", lx: cx + r0 * S + 5, ly: cy - 5 },
      ];
      rings.forEach((rg) => {
        out += `<circle cx="${cx}" cy="${cy}" r="${(rg.r * S).toFixed(1)}" fill="${rg.col}" fill-opacity="${rg.op}" stroke="${rg.col}" stroke-width="1.6"${rg.dash ? ` stroke-dasharray="${rg.dash}"` : ""}/>`;
        out += `<text x="${rg.lx.toFixed(1)}" y="${rg.ly.toFixed(1)}" font-size="9.5" fill="${rg.col}" font-weight="700">${rg.lbl}</text>`;
      });

      const ang = phase * Math.PI * 2;
      const px = cx + r1 * S * Math.cos(ang);
      const py = cy + r1 * S * Math.sin(ang);
      out += `<circle cx="${cx}" cy="${cy}" r="3.5" fill="#10b981"/>`;
      out += `<text x="${cx + 5}" y="${cy + 13}" font-size="9.5" fill="currentColor" opacity="0.85">z_t = 2+${t.toFixed(0)}i</text>`;
      out += `<circle cx="${px.toFixed(1)}" cy="${py.toFixed(1)}" r="4.2" fill="#3b82f6" stroke="#ffffff" stroke-width="1.2"/>`;
      out += `<text x="16" y="22" font-size="9.5" fill="currentColor" opacity="0.88">Zero-free B(z_t, r₃) · s=1 outside</text>`;
      out += `<text x="16" y="36" font-size="9.5" fill="#f59e0b">min Re = ${(2 - r3).toFixed(3)} &gt; 0.5</text>`;
      bcSvg.innerHTML = out;

      el("cc-lp-a-val").textContent = a.toFixed(2);
      el("cc-lp-t-val").textContent = t.toFixed(0);
      el("cc-bc-m1").textContent = `${r1.toFixed(3)} / ${r2.toFixed(3)} / ${r3.toFixed(3)}`;
      el("cc-bc-m2").textContent = theta.toFixed(4);
      el("cc-bc-m3").textContent = reLog.toFixed(3);
      el("cc-bc-m4").textContent = (3 * (t + 3.5)).toFixed(1);
    }

    function drawPerron(st) {
      const { y, T } = st;
      const u = Math.log(y);
      const isLeft = y > 1.0;
      const bound = (y * y) / (Math.PI * T * Math.abs(u));
      const W = 460, H = 260;
      const x0 = 230, cy = 128;
      const xMain = 315, xFar = isLeft ? 88 : 398;
      const yTop = 44, yBot = 212;
      const col = isLeft ? "#3b82f6" : "#f59e0b";

      let out = "";
      out += `<line x1="20" y1="${cy}" x2="${W - 20}" y2="${cy}" stroke="currentColor" opacity="0.24"/>`;
      out += `<line x1="${x0}" y1="18" x2="${x0}" y2="${H - 22}" stroke="currentColor" opacity="0.24"/>`;
      out += `<text x="${x0 - 6}" y="${cy + 14}" font-size="9.5" text-anchor="end" fill="currentColor" opacity="0.8">0</text>`;
      out += `<text x="${xMain + 5}" y="${cy + 14}" font-size="9.5" fill="currentColor" opacity="0.8">2</text>`;
      out += `<text x="${isLeft ? xFar - 6 : xFar + 6}" y="${cy + 14}" font-size="9.5" text-anchor="${isLeft ? "end" : "start"}" fill="${col}">${isLeft ? "−R → −∞" : "+R → +∞"}</text>`;
      out += `<text x="${isLeft ? xMain + 6 : xMain - 6}" y="${yTop + 4}" font-size="9.5" text-anchor="${isLeft ? "start" : "end"}" fill="currentColor" opacity="0.8">2+${T.toFixed(0)}i</text>`;
      out += `<text x="${isLeft ? xMain + 6 : xMain - 6}" y="${yBot - 2}" font-size="9.5" text-anchor="${isLeft ? "start" : "end"}" fill="currentColor" opacity="0.8">2−${T.toFixed(0)}i</text>`;

      const rx = Math.min(xMain, xFar), rw = Math.abs(xMain - xFar);
      out += `<rect x="${rx}" y="${yTop}" width="${rw}" height="${yBot - yTop}" fill="${col}" fill-opacity="0.11" stroke="${col}" stroke-width="2"/>`;
      out += `<line x1="${xMain}" y1="${yBot}" x2="${xMain}" y2="${yTop}" stroke="#10b981" stroke-width="2.8"/>`;

      // Pole at s = 0
      out += `<circle cx="${x0}" cy="${cy}" r="6" fill="${isLeft ? "#ef4444" : "#64748b"}" fill-opacity="0.25" stroke="${isLeft ? "#ef4444" : "#64748b"}" stroke-width="1.8"/>`;
      out += `<text x="${x0}" y="${cy - 10}" font-size="9.5" text-anchor="middle" fill="${isLeft ? "#ef4444" : "currentColor"}">${isLeft ? "pole s=0 (Res=1 inside)" : "s=0 outside (Res=0)"}</text>`;

      // Animated tracer dot around rectangle
      const pts = isLeft
        ? [[xMain, yBot], [xMain, yTop], [xFar, yTop], [xFar, yBot]]
        : [[xMain, yBot], [xMain, yTop], [xFar, yTop], [xFar, yBot]];
      const seg = Math.floor(phase * 4) % 4;
      const frac = (phase * 4) - Math.floor(phase * 4);
      const pA = pts[seg], pB = pts[(seg + 1) % 4];
      const dx = pA[0] + (pB[0] - pA[0]) * frac;
      const dy = pA[1] + (pB[1] - pA[1]) * frac;
      out += `<circle cx="${dx.toFixed(1)}" cy="${dy.toFixed(1)}" r="4.8" fill="${col}" stroke="#ffffff" stroke-width="1.4"/>`;

      out += `<text x="20" y="24" font-size="10.2" font-weight="700" fill="${col}">${isLeft ? "Case A (y > 1): close LEFT · P_T(y) → 1" : "Case B (0 < y < 1): close RIGHT · P_T(y) → 0"}</text>`;
      out += `<text x="${W / 2}" y="${H - 8}" font-size="9.5" text-anchor="middle" fill="currentColor" opacity="0.78">Vertical tail: (2T/R)·y^${isLeft ? "−R" : "+R"} → 0 · Horiz ≤ y²/(πT|ln y|)</text>`;
      prSvg.innerHTML = out;

      el("cc-lp-y-val").textContent = y.toFixed(2);
      el("cc-lp-T-val").textContent = T.toFixed(0);
      el("cc-pr-m1").textContent = (u >= 0 ? "+" : "") + u.toFixed(4);
      el("cc-pr-m2").textContent = isLeft ? "1 (enclosed)" : "0 (outside)";
      el("cc-pr-m3").textContent = bound.toExponential(2);
      el("cc-pr-m4").textContent = "16.198·x⁻²";
    }

    function render() {
      const st = getState();
      drawDisks(st);
      drawPerron(st);
    }

    function tick() {
      if (animOn) {
        phase = (phase + 0.0045) % 1.0;
        render();
      }
      rafId = window.requestAnimationFrame(tick);
    }

    [aIn, tIn, yIn, TIn].forEach((inp) => inp.addEventListener("input", render));
    playBtn.addEventListener("click", () => {
      animOn = !animOn;
      playBtn.textContent = animOn ? "Pause animation" : "Play animation";
    });
    render();
    if (!window.matchMedia || !window.matchMedia("(prefers-reduced-motion: reduce)").matches) {
      rafId = window.requestAnimationFrame(tick);
    } else {
      animOn = false;
      playBtn.textContent = "Play animation";
    }
  }


  function initArctanRectLab() {
    const svg = el("cc-arctan-svg");
    if (!svg) return;
    const aIn = el("cc-ar-a");
    const bIn = el("cc-ar-b");
    const TIn = el("cc-ar-T");
    const btnIn = el("cc-ar-inside");
    const btnOut = el("cc-ar-outside");
    const playBtn = el("cc-ar-play");
    let animOn = true;
    let phase = 0.0;
    let rafId = null;

    function getState() {
      let a = parseFloat(aIn.value);
      let b = parseFloat(bIn.value);
      if (Math.abs(a) < 0.15) a = a < 0 ? -0.2 : 0.2;
      if (Math.abs(b) < 0.15) b = b < 0 ? -0.2 : 0.2;
      if (b <= a + 0.3) b = a + 0.4;
      const T = parseFloat(TIn.value);
      return { a, b, T };
    }

    function draw(st) {
      const { a, b, T } = st;
      const V = 2 * (Math.atan(T / b) - Math.atan(T / a));
      const H = 2 * (Math.atan(b / T) - Math.atan(a / T));
      const tot = V + H;
      const inside = a < 0 && 0 < b;
      const W = 560, Ht = 185;
      const ox = 250, oy = 95, sx = 54, sy = 17.5;
      const px = (re) => ox + re * sx;
      const py = (im) => oy - im * sy;
      const xL = px(a), xR = px(b), yT = py(T), yB = py(-T);
      const col = inside ? "#3b82f6" : "#f59e0b";

      let out = "";
      out += `<rect x="${xL.toFixed(1)}" y="${yT.toFixed(1)}" width="${(xR - xL).toFixed(1)}" height="${(yB - yT).toFixed(1)}" fill="${col}" fill-opacity="0.10" stroke="${col}" stroke-width="2.0"/>`;
      out += `<line x1="28" y1="${oy}" x2="${W - 24}" y2="${oy}" stroke="currentColor" opacity="0.28"/>`;
      out += `<line x1="${ox}" y1="16" x2="${ox}" y2="${Ht - 18}" stroke="currentColor" opacity="0.28"/>`;
      out += `<circle cx="${ox}" cy="${oy}" r="6" fill="none" stroke="${inside ? "#ef4444" : "#94a3b8"}" stroke-width="2"/>`;
      out += `<text x="${ox}" y="${oy - 12}" font-size="9.5" text-anchor="middle" fill="${inside ? "#ef4444" : "currentColor"}" font-weight="700">${inside ? "pole s=0 inside" : "s=0 outside"}</text>`;
      out += `<text x="${(xL - 6).toFixed(1)}" y="${(oy + 14).toFixed(1)}" font-size="9" text-anchor="end" fill="currentColor" opacity="0.8">a=${a.toFixed(1)}</text>`;
      out += `<text x="${(xR + 6).toFixed(1)}" y="${(oy + 14).toFixed(1)}" font-size="9" text-anchor="start" fill="currentColor" opacity="0.8">b=${b.toFixed(1)}</text>`;
      out += `<text x="${(xR + 8).toFixed(1)}" y="${(yT + 4).toFixed(1)}" font-size="9" fill="currentColor" opacity="0.8">+${T.toFixed(1)}i</text>`;
      out += `<text x="${(xR + 8).toFixed(1)}" y="${(yB + 3).toFixed(1)}" font-size="9" fill="currentColor" opacity="0.8">−${T.toFixed(1)}i</text>`;
      out += `<text x="34" y="24" font-size="10.5" fill="${col}" font-weight="700">${inside ? "a < 0 < b  ⇒  ∮ ds/s = 2πi" : (a > 0 ? "0 < a < b" : "a < b < 0") + "  ⇒  ∮ ds/s = 0"}</text>`;
      out += `<text x="${W / 2}" y="${Ht - 5}" font-size="9" text-anchor="middle" fill="currentColor" opacity="0.72">arctan(x) + arctan(1/x) = (π/2)·sgn(x)  ·  zero residue theory required</text>`;

      const u = phase % 1;
      let dx, dy;
      if (u < 0.25) { const q = u / 0.25; dx = xL + q * (xR - xL); dy = yB; }
      else if (u < 0.5) { const q = (u - 0.25) / 0.25; dx = xR; dy = yB - q * (yB - yT); }
      else if (u < 0.75) { const q = (u - 0.5) / 0.25; dx = xR - q * (xR - xL); dy = yT; }
      else { const q = (u - 0.75) / 0.25; dx = xL; dy = yT + q * (yB - yT); }
      out += `<circle cx="${dx.toFixed(1)}" cy="${dy.toFixed(1)}" r="4.8" fill="${col}" stroke="#fff" stroke-width="1.3"/>`;
      svg.innerHTML = out;

      el("cc-ar-a-val").textContent = a.toFixed(1);
      el("cc-ar-b-val").textContent = b.toFixed(1);
      el("cc-ar-T-val").textContent = T.toFixed(1);
      el("cc-ar-vert").textContent = `${V >= 0 ? "" : "−"}${Math.abs(V).toFixed(6)}i`;
      el("cc-ar-horiz").textContent = `${H >= 0 ? "" : "−"}${Math.abs(H).toFixed(6)}i`;
      el("cc-ar-total").textContent = Math.abs(tot) < 1e-9 ? "0 (exact)" : `${tot.toFixed(6)}i (2πi)`;
      el("cc-ar-sgn").textContent = `sgn(b)−sgn(a) = ${(b > 0 ? 1 : -1) - (a > 0 ? 1 : -1)}`;
    }

    function tick() {
      if (animOn) phase += 0.0045;
      draw(getState());
      rafId = animOn ? requestAnimationFrame(tick) : null;
    }

    [aIn, bIn, TIn].forEach((inp) => inp.addEventListener("input", () => draw(getState())));
    btnIn.addEventListener("click", () => { aIn.value = "-2.0"; bIn.value = "2.0"; TIn.value = "2.0"; draw(getState()); });
    btnOut.addEventListener("click", () => { aIn.value = "0.8"; bIn.value = "3.0"; TIn.value = "2.0"; draw(getState()); });
    playBtn.addEventListener("click", () => {
      animOn = !animOn;
      playBtn.textContent = animOn ? "Pause animation" : "Play animation";
      if (animOn && !rafId) rafId = requestAnimationFrame(tick);
    });

    if (!window.matchMedia || !window.matchMedia("(prefers-reduced-motion: reduce)").matches) {
      rafId = requestAnimationFrame(tick);
    } else {
      animOn = false;
      playBtn.textContent = "Play animation";
      draw(getState());
    }
  }

  function init() {
    initPrimeTensorLab();
    initVolterraCompressionLab();
    initScaleParityLab();
    initLittlewoodPerronLab();
    initArctanRectLab();
    initStandaloneDag();
    initDataPanels();
  }
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
