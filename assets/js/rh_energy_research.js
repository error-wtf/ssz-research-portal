/* Interactive visualizations for rh-energy-research.html (CSP-clean, zero external deps).
 * Human research authors: Carmen Casu & Lino Philipp Casu.
 * Visualizations illustrate exact verified formulas and computed arithmetic checks; they never replace proofs.
 */
(function () {
  "use strict";

  const NS = "http://www.w3.org/2000/svg";
  function el(tag, attrs, text) {
    const n = document.createElementNS(NS, tag);
    if (attrs) {
      for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, String(v));
    }
    if (text !== undefined) n.textContent = String(text);
    return n;
  }
  function clear(node) { while (node && node.firstChild) node.removeChild(node.firstChild); }

  function mobiusSieve(N) {
    const mu = new Int8Array(N + 1).fill(1);
    mu[0] = 0;
    const isP = new Uint8Array(N + 1).fill(1);
    for (let p = 2; p <= N; p++) {
      if (isP[p]) {
        for (let k = p; k <= N; k += p) { isP[k] = 0; mu[k] = -mu[k]; }
        for (let k = p * p; k <= N; k += p * p) mu[k] = 0;
      }
    }
    return mu;
  }
  const MU = mobiusSieve(400);
  const M_PREF = new Int32Array(MU.length);
  for (let i = 1; i < MU.length; i++) M_PREF[i] = M_PREF[i - 1] + MU[i];

  function gcd(a, b) {
    a = Math.abs(a); b = Math.abs(b);
    while (b) { const t = a % b; a = b; b = t; }
    return a;
  }

  function shellEnergy(h, a) {
    let s = 0, pref = 0;
    for (let k = 0; k < h - 1; k++) {
      pref += a[k];
      const t = h + k + 1;
      s += pref * pref * (1 / (t * t) - 1 / ((t + 1) * (t + 1)));
    }
    pref += a[h - 1];
    s += pref * pref / (4 * h * h);
    return s;
  }

  /* Real computed reference values from verify_energy_addendum.py */
  const SHELL_REF = [
    { h: 100,    L: 10,  blocks: 10,  Q_mu: 3.1280e-3, Q_c: 3.1345e-3, Q_r: 7.8272e-5, share: 2.50,  lo: 1.1613e-3, hi: 5.5950e-3, Sk: -9 },
    { h: 1000,   L: 32,  blocks: 32,  Q_mu: 4.9589e-5, Q_c: 4.6540e-5, Q_r: 1.9013e-6, share: 3.83,  lo: 6.3813e-6, hi: 1.2840e-4, Sk: 3 },
    { h: 10000,  L: 100, blocks: 100, Q_mu: 1.1670e-5, Q_c: 1.1695e-5, Q_r: 7.1157e-8, share: 0.61,  lo: 3.7788e-6, hi: 2.4663e-5, Sk: 49 },
    { h: 50000,  L: 224, blocks: 224, Q_mu: 1.3839e-6, Q_c: 1.3752e-6, Q_r: 6.4818e-9, share: 0.47,  lo: 3.6595e-7, hi: 3.2377e-6, Sk: -71 },
    { h: 100000, L: 317, blocks: 316, Q_mu: 5.3278e-7, Q_c: 5.3480e-7, Q_r: 2.3231e-9, share: 0.44,  lo: 8.4637e-8, hi: 1.4238e-6, Sk: 47 }
  ];

  /* 1. Gram Matrix Heatmap G_h(i, j) = 1 / max(h+i+1, h+j+1)^2 */
  function renderGram() {
    const svg = document.getElementById("er-gram-svg");
    const slider = document.getElementById("er-gram-h");
    if (!svg || !slider) return;
    const h = parseInt(slider.value, 10);
    document.getElementById("er-gram-h-val").textContent = h;
    clear(svg);
    const pad = 28, size = 210, cell = size / h;
    const maxW = 1 / ((h + 1) * (h + 1));
    const minW = 1 / (4 * h * h);
    let detLog = 0;
    for (let i = 0; i < h; i++) {
      const ni = h + i + 1;
      for (let j = 0; j < h; j++) {
        const nj = h + j + 1;
        const w = 1 / (Math.max(ni, nj) * Math.max(ni, nj));
        const t = maxW === minW ? 1 : (w - minW) / (maxW - minW);
        const r = Math.round(30 + 29 * t);
        const g = Math.round(64 + 130 * t);
        const b = Math.round(135 + 111 * t);
        svg.appendChild(el("rect", { x: pad + j * cell, y: 18 + i * cell, width: Math.ceil(cell), height: Math.ceil(cell), fill: `rgb(${r},${g},${b})` }));
      }
      const diag = i === h - 1 ? 1 / (4 * h * h) : 1 / (ni * ni) - 1 / ((ni + 1) * (ni + 1));
      detLog += Math.log(diag);
    }
    svg.appendChild(el("rect", { x: pad, y: 18, width: size, height: size, fill: "none", stroke: "#94a3b8", "stroke-width": 1 }));
    svg.appendChild(el("text", { x: pad + size + 16, y: 42, fill: "currentColor", "font-size": 12, "font-weight": 700 }, "Exact Cholesky Factorization"));
    svg.appendChild(el("text", { x: pad + size + 16, y: 64, fill: "currentColor", "font-size": 11 }, `U · G_${h} · Uᵀ = diag(d_i)`));
    svg.appendChild(el("text", { x: pad + size + 16, y: 86, fill: "currentColor", "font-size": 11 }, `max G_{i,j} = 1/${(h + 1) * (h + 1)}`));
    svg.appendChild(el("text", { x: pad + size + 16, y: 106, fill: "currentColor", "font-size": 11 }, `min G_{i,j} = 1/${4 * h * h}`));
    svg.appendChild(el("text", { x: pad + size + 16, y: 132, fill: "#10b981", "font-size": 11, "font-weight": 600 }, `det(G_${h}) > 0 (strictly PD)`));
    svg.appendChild(el("text", { x: pad + size + 16, y: 152, fill: "currentColor", "font-size": 11 }, `ln det(G_${h}) ≈ ${detLog.toFixed(2)}`));
    svg.appendChild(el("text", { x: pad + size / 2, y: 244, "text-anchor": "middle", fill: "currentColor", "font-size": 10 }, `n, m ∈ (${h}, ${2 * h}] — L² embedding: G_{i,j} = ⟨f_n, f_m⟩`));
    document.getElementById("er-gram-m1").textContent = `${detLog.toFixed(2)}`;
    document.getElementById("er-gram-m2").textContent = `${(maxW / minW).toFixed(2)}×`;
  }

  /* 2. Dyadic Shell Coupling Matrix & Factor-5 Bound */
  function renderDyadic() {
    const svg = document.getElementById("er-dyadic-svg");
    const slider = document.getElementById("er-dyadic-k");
    if (!svg || !slider) return;
    const K = parseInt(slider.value, 10);
    document.getElementById("er-dyadic-k-val").textContent = K;
    clear(svg);
    const pad = 42, size = 190, cell = size / K;
    let totalRow = 0;
    for (let i = 0; i < K; i++) {
      let row = 0;
      for (let j = 0; j < K; j++) {
        const w = i === j ? 1 : Math.pow(2, 1 - Math.abs(j - i));
        row += w;
        const alpha = Math.min(0.95, 0.12 + 0.8 * w);
        const fill = i === j ? `rgba(59,130,246,${alpha})` : `rgba(245,158,11,${alpha})`;
        svg.appendChild(el("rect", { x: pad + j * cell, y: 20 + i * cell, width: cell - 1, height: cell - 1, fill, rx: 2 }));
        if (cell >= 24) {
          svg.appendChild(el("text", { x: pad + j * cell + cell / 2, y: 20 + i * cell + cell / 2 + 4, "text-anchor": "middle", fill: "currentColor", "font-size": 9 }, w >= 0.25 ? w.toFixed(i === j ? 0 : 2) : ""));
        }
      }
      totalRow = Math.max(totalRow, row);
    }
    svg.appendChild(el("text", { x: pad + size + 16, y: 46, fill: "currentColor", "font-size": 12, "font-weight": 700 }, "Row-Sum Envelope"));
    svg.appendChild(el("text", { x: pad + size + 16, y: 68, fill: "currentColor", "font-size": 11 }, "Diagonal: 1 · Q_j"));
    svg.appendChild(el("text", { x: pad + size + 16, y: 88, fill: "currentColor", "font-size": 11 }, "Cross (i≠j): 2^{1−|j−i|} √(Q_i Q_j)"));
    svg.appendChild(el("text", { x: pad + size + 16, y: 114, fill: "#10b981", "font-size": 12, "font-weight": 700 }, `Max row sum = ${totalRow.toFixed(4)} < 5`));
    svg.appendChild(el("text", { x: pad + size + 16, y: 136, fill: "currentColor", "font-size": 11 }, "Limit K → ∞: 1 + 2·∑_{m≥1} 2^{1−m} = 5"));
    svg.appendChild(el("text", { x: pad + size / 2, y: 228, "text-anchor": "middle", fill: "currentColor", "font-size": 10 }, `K = ${K} dyadic shells I_j = (2^j H, 2^{j+1} H]`));
    document.getElementById("er-dyadic-m1").textContent = `${totalRow.toFixed(4)}`;
    document.getElementById("er-dyadic-m2").textContent = "5.0000";
  }

  /* 3. B14 Shell Energy Flow J_{H,B} - J_{K,B} */
  function renderFlow() {
    const svg = document.getElementById("er-flow-svg");
    const slider = document.getElementById("er-flow-k");
    if (!svg || !slider) return;
    const K = parseInt(slider.value, 10);
    const H = 20, B = 200;
    document.getElementById("er-flow-k-val").textContent = K;
    clear(svg);
    let Delta = 0;
    for (let n = H + 1; n <= K; n++) Delta += MU[n];
    let interior = 0;
    let pref = 0;
    for (let n = H + 1; n <= K; n++) {
      pref += MU[n];
      if (n < K) interior += 2 * pref * pref * (0.5 / (n * n) - 0.5 / ((n + 1) * (n + 1)));
    }
    /* exact integral of (M(x)-M(H))^2 / x^3 over (H, K] */
    interior = 0; pref = 0;
    for (let n = H + 1; n < K; n++) {
      pref += MU[n];
      interior += pref * pref * (1 / (n * n) - 1 / ((n + 1) * (n + 1)));
    }
    let tailMu = 0;
    for (let n = K + 1; n <= B; n++) tailMu += MU[n] / (n * n);
    const cross = 2 * Delta * tailMu;
    const term = (Delta * Delta) / (K * K);
    const total = interior + cross + term;
    const vals = [
      { label: "Interior ∫", v: interior, color: "#3b82f6" },
      { label: "Signed cross", v: cross, color: cross >= 0 ? "#10b981" : "#ef4444" },
      { label: "Terminal Δ²/K²", v: term, color: "#f59e0b" },
      { label: "J_{H,B}−J_{K,B}", v: total, color: "#8b5cf6" }
    ];
    const maxAbs = Math.max(1e-6, ...vals.map(x => Math.abs(x.v)));
    const midY = 135, scale = 88 / maxAbs;
    svg.appendChild(el("line", { x1: 30, y1: midY, x2: 430, y2: midY, stroke: "#94a3b8", "stroke-width": 1 }));
    vals.forEach((d, i) => {
      const x = 48 + i * 95, hBar = Math.abs(d.v) * scale;
      const y = d.v >= 0 ? midY - hBar : midY;
      svg.appendChild(el("rect", { x, y, width: 64, height: Math.max(2, hBar), fill: d.color, rx: 4, opacity: 0.88 }));
      svg.appendChild(el("text", { x: x + 32, y: d.v >= 0 ? y - 6 : y + hBar + 13, "text-anchor": "middle", fill: "currentColor", "font-size": 10, "font-weight": 600 }, d.v.toExponential(2)));
      svg.appendChild(el("text", { x: x + 32, y: 240, "text-anchor": "middle", fill: "currentColor", "font-size": 10 }, d.label));
    });
    document.getElementById("er-flow-m1").textContent = `Δ = ${Delta}`;
    document.getElementById("er-flow-m2").textContent = total.toExponential(3);
  }

  /* 4. Block Projection & Endpoint-Corrected Trapezoidal Budget */
  function renderBlock() {
    const svg = document.getElementById("er-block-svg");
    const slider = document.getElementById("er-block-h");
    if (!svg || !slider) return;
    const idx = parseInt(slider.value, 10);
    const row = SHELL_REF[idx];
    clear(svg);
    const maxV = Math.max(row.hi, row.Q_c, row.Q_mu);
    const bars = [
      { label: "B/(24h³)+S²/(8h²)", v: row.lo, color: "#64748b" },
      { label: "Q_h(c)", v: row.Q_c, color: "#3b82f6" },
      { label: "Q_h(μ)", v: row.Q_mu, color: "#10b981" },
      { label: "Q_h(r) rest", v: row.Q_r, color: "#f59e0b" },
      { label: "B/h³+S²/(4h²)", v: row.hi, color: "#ef4444" }
    ];
    const base = 185, hMax = 140;
    svg.appendChild(el("line", { x1: 24, y1: base, x2: 438, y2: base, stroke: "#94a3b8", "stroke-width": 1 }));
    bars.forEach((d, i) => {
      const x = 32 + i * 81;
      const barH = Math.max(3, (d.v / maxV) * hMax);
      svg.appendChild(el("rect", { x, y: base - barH, width: 58, height: barH, fill: d.color, rx: 4, opacity: 0.88 }));
      svg.appendChild(el("text", { x: x + 29, y: base - barH - 5, "text-anchor": "middle", fill: "currentColor", "font-size": 9 }, d.v.toExponential(2)));
      svg.appendChild(el("text", { x: x + 29, y: base + 15, "text-anchor": "middle", fill: "currentColor", "font-size": 8.5 }, d.label));
    });
    svg.appendChild(el("text", { x: 230, y: 224, "text-anchor": "middle", fill: "currentColor", "font-size": 10 }, `h = ${row.h.toLocaleString()} · L = ${row.L} · ${row.blocks} blocks · S_k = ${row.Sk}`));
    document.getElementById("er-block-h-val").textContent = row.h.toLocaleString();
    document.getElementById("er-block-m1").textContent = `${row.share.toFixed(2)}%`;
    document.getElementById("er-block-m2").textContent = `${row.Q_c.toExponential(3)} ∈ [${row.lo.toExponential(2)}, ${row.hi.toExponential(2)}]`;
  }

  /* 5. Courant-Fischer Eigenvalue Tail Majorant 8 / (h k^2) */
  function renderEigen() {
    const svg = document.getElementById("er-eig-svg");
    const slider = document.getElementById("er-eig-h");
    if (!svg || !slider) return;
    const h = parseInt(slider.value, 10);
    document.getElementById("er-eig-h-val").textContent = h;
    clear(svg);
    /* Plot log10 of 8/(h k^2) and exact trace upper bound 1/(4h) across k=1..min(h-1,24) */
    const Kmax = Math.min(h - 1, 24);
    const padL = 48, padR = 20, padT = 22, padB = 34;
    const W = 460 - padL - padR, H = 220 - padT - padB;
    const ys = [];
    for (let k = 1; k <= Kmax; k++) ys.push(8 / (h * k * k));
    const maxY = Math.log10(ys[0] * 1.2);
    const minY = Math.log10(ys[ys.length - 1] * 0.7);
    const xPos = k => padL + ((k - 1) / Math.max(1, Kmax - 1)) * W;
    const yPos = v => padT + ((maxY - Math.log10(v)) / Math.max(0.1, maxY - minY)) * H;

    svg.appendChild(el("rect", { x: padL, y: padT, width: W, height: H, fill: "none", stroke: "#94a3b8", "stroke-width": 1 }));
    let pts = "";
    for (let k = 1; k <= Kmax; k++) {
      const px = xPos(k), py = yPos(ys[k - 1]);
      pts += `${px.toFixed(1)},${py.toFixed(1)} `;
      svg.appendChild(el("circle", { cx: px, cy: py, r: 3.3, fill: "#3b82f6" }));
    }
    svg.appendChild(el("polyline", { points: pts.trim(), fill: "none", stroke: "#3b82f6", "stroke-width": 2 }));
    /* Compare L = ceil(sqrt(h)) reference point */
    const kRef = Math.min(Kmax, Math.ceil(Math.sqrt(h)));
    const yRef = yPos(8 / (h * kRef * kRef));
    svg.appendChild(el("circle", { cx: xPos(kRef), cy: yRef, r: 6, fill: "none", stroke: "#10b981", "stroke-width": 2 }));
    svg.appendChild(el("text", { x: padL + W - 4, y: padT + 16, "text-anchor": "end", fill: "#10b981", "font-size": 10, "font-weight": 600 }, `k ≈ ⌈√h⌉ = ${Math.ceil(Math.sqrt(h))}: λ_{k+1} ≤ ${(8 / (h * Math.ceil(Math.sqrt(h)) ** 2)).toExponential(2)}`));
    svg.appendChild(el("text", { x: padL + W / 2, y: 208, "text-anchor": "middle", fill: "currentColor", "font-size": 10 }, `Rank index k (log₁₀ scale of bound 8 / (h · k²) for G_${h})`));
    svg.appendChild(el("text", { x: 10, y: padT + 10, fill: "currentColor", "font-size": 9 }, ys[0].toExponential(1)));
    svg.appendChild(el("text", { x: 10, y: padT + H, fill: "currentColor", "font-size": 9 }, ys[ys.length - 1].toExponential(1)));
    document.getElementById("er-eig-m1").textContent = (8 / h).toExponential(3);
    document.getElementById("er-eig-m2").textContent = (8 / (h * Math.ceil(Math.sqrt(h)) ** 2)).toExponential(3);
  }

  /* 6. Shell Farey Discrepancy D_b(u) & First Fourier Mode */
  function renderFarey() {
    const svg = document.getElementById("er-farey-svg");
    const slider = document.getElementById("er-farey-h");
    if (!svg || !slider) return;
    const h = parseInt(slider.value, 10);
    const b = 2 * h;
    document.getElementById("er-farey-h-val").textContent = `${h}, b = ${b}`;
    clear(svg);
    const samples = 240;
    const vals = [];
    const fracs = [];
    let phiSum = 0;
    for (let q = h + 1; q <= b; q++) {
      for (let a = 1; a <= q; a++) {
        if (gcd(a, q) === 1) { fracs.push(a / q); phiSum++; }
      }
    }
    fracs.sort((x, y) => x - y);
    let idx = 0, maxA = 1;
    for (let i = 0; i <= samples; i++) {
      const u = i / samples;
      while (idx < fracs.length && fracs[idx] <= u) idx++;
      const d = idx - phiSum * u;
      vals.push({ u, d });
      if (Math.abs(d) > maxA) maxA = Math.abs(d);
    }
    const padL = 36, padR = 16, padT = 20, padB = 30;
    const W = 460 - padL - padR, H = 220 - padT - padB;
    const midY = padT + H / 2;
    svg.appendChild(el("rect", { x: padL, y: padT, width: W, height: H, fill: "none", stroke: "#94a3b8", "stroke-width": 1 }));
    svg.appendChild(el("line", { x1: padL, y1: midY, x2: padL + W, y2: midY, stroke: "#94a3b8", "stroke-dasharray": "4,3", "stroke-width": 1 }));
    let pts = "";
    for (const p of vals) {
      pts += `${(padL + p.u * W).toFixed(1)},${(midY - (p.d / (maxA * 1.15)) * (H / 2)).toFixed(1)} `;
    }
    svg.appendChild(el("polyline", { points: pts.trim(), fill: "none", stroke: "#f59e0b", "stroke-width": 1.8 }));
    svg.appendChild(el("text", { x: padL + W / 2, y: 208, "text-anchor": "middle", fill: "currentColor", "font-size": 10 }, `Shell Farey discrepancy D_${b}(u) on [0, 1] · D(0) = D(1) = 0`));
    const mdiff = M_PREF[b] - M_PREF[h];
    const mode1 = Math.abs(mdiff) / (2 * Math.PI);
    document.getElementById("er-farey-m1").textContent = `${mdiff}`;
    document.getElementById("er-farey-m2").textContent = mode1.toFixed(5);
  }

  function init() {
    [
      ["er-gram-h", renderGram],
      ["er-dyadic-k", renderDyadic],
      ["er-flow-k", renderFlow],
      ["er-block-h", renderBlock],
      ["er-eig-h", renderEigen],
      ["er-farey-h", renderFarey]
    ].forEach(([id, fn]) => {
      const node = document.getElementById(id);
      if (node) { node.addEventListener("input", fn); fn(); }
    });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
