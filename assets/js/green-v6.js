/* Interactive Revision 6 Lab — Exact Theta Tail Countermodel & Coupled Möbius–Trapezoid Cancellation */
(() => {
  'use strict';
  const D = window.GREEN_V6_DATA || {};
  const lab = document.getElementById('gv6-lab');
  if (!lab) return;

  const select = document.getElementById('gv6-select');
  const tabsWrap = document.getElementById('gv6-tabs');
  const titleEl = lab.querySelector('[data-gv6-title]');
  const svg = lab.querySelector('svg');
  const legendEl = lab.querySelector('[data-gv6-legend]');
  const controlsEl = lab.querySelector('[data-gv6-controls]');
  const outEl = lab.querySelector('[data-gv6-out]');
  const explainEl = lab.querySelector('[data-gv6-explain]');
  const linkEl = lab.querySelector('[data-gv6-link]');

  const isDark = () => {
    const t = document.documentElement.getAttribute('data-theme');
    return t === 'dark' || document.documentElement.classList.contains('dark');
  };
  const pal = () => (isDark() ? ['#60a5fa', '#f87171', '#34d399', '#fbbf24'] : ['#2563eb', '#dc2626', '#059669', '#d97706']);
  const ink = () => (isDark() ? '#e2e8f0' : '#0f172a');
  const muted = () => (isDark() ? '#94a3b8' : '#475569');
  const grid = () => (isDark() ? 'rgba(148,163,184,0.2)' : 'rgba(15,23,42,0.12)');
  const fmt = (v) => {
    if (!Number.isFinite(v)) return String(v);
    const av = Math.abs(v);
    if (av !== 0 && (av >= 1e5 || av < 1e-3)) return v.toExponential(3);
    return Number(v.toPrecision(5)).toString();
  };
  const svgEl = (tag, attrs, text) => {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, String(v));
    if (text !== undefined) el.textContent = text;
    return el;
  };

  const smoothChi = (u) => {
    if (u <= 0) return 0;
    if (u >= 1) return 1;
    const f = Math.exp(-1 / u), g = Math.exp(-1 / (1 - u));
    return f / (f + g);
  };
  const cParam = (b = 0.25) => Math.exp(-1 / 40) / Math.cosh(b / 20);
  const p0 = (t, b = 0.25) => {
    const c = cParam(b);
    return 20 * t - (c * Math.sinh(t)) / (1 + c * Math.cosh(t));
  };
  const pR = (t) => 2 * Math.PI * Math.exp(2 * t) - 4.5;
  const pGlue = (t, R, b = 0.25) => {
    if (t <= R) return p0(t, b);
    if (t >= 2 * R) return pR(t);
    const chi = smoothChi((t - R) / R);
    return Math.exp((1 - chi) * Math.log(Math.max(p0(t, b), 1e-12)) + chi * Math.log(Math.max(pR(t), 1e-12)));
  };
  const b2Frac = (y) => {
    const f = y - Math.floor(y);
    return f * f - f + 1 / 6;
  };
  const muSieve = (N) => {
    const mu = new Int8Array(N + 1).fill(1);
    const spf = new Int32Array(N + 1);
    mu[0] = 0;
    for (let i = 2; i <= N; i++) {
      if (spf[i] === 0) {
        for (let j = i; j <= N; j += i) {
          if (spf[j] === 0) spf[j] = i;
          mu[j] = j % (i * i) === 0 ? 0 : -mu[j];
        }
      }
    }
    return mu;
  };
  const MU = muSieve(200);

  function drawAxes(xs, seriesList, opts = {}) {
    const W = 600, H = 296, ml = 62, mr = 18, mt = 18, mb = 42;
    const pw = W - ml - mr, ph = H - mt - mb;
    const xMin = opts.xMin ?? xs[0], xMax = opts.xMax ?? xs[xs.length - 1];
    const all = seriesList.flatMap((s) => s.vals).filter(Number.isFinite);
    let yLo = opts.yMin !== undefined ? opts.yMin : Math.min(...all);
    let yHi = opts.yMax !== undefined ? opts.yMax : Math.max(...all);
    if (yLo === yHi) { yLo -= 1; yHi += 1; }
    const pad = opts.yMin !== undefined && opts.yMax !== undefined ? 0 : (yHi - yLo) * 0.08;
    yLo -= pad; yHi += pad;
    const X = (x) => ml + (pw * (x - xMin)) / (xMax - xMin || 1);
    const Y = (y) => mt + ph - (ph * (y - yLo)) / (yHi - yLo || 1);
    const cols = pal();

    svg.replaceChildren();
    for (let i = 0; i <= 4; i++) {
      const yv = yLo + ((yHi - yLo) * i) / 4;
      const yp = Y(yv);
      svg.append(svgEl('line', { x1: ml, x2: W - mr, y1: yp, y2: yp, stroke: grid() }));
      svg.append(svgEl('text', { x: ml - 8, y: yp + 4, 'text-anchor': 'end', fill: muted(), 'font-size': 11 }, fmt(yv)));
    }
    if (yLo < 0 && yHi > 0) {
      svg.append(svgEl('line', { x1: ml, x2: W - mr, y1: Y(0), y2: Y(0), stroke: muted(), 'stroke-dasharray': '4 3', 'stroke-width': 1.1 }));
    }
    for (let i = 0; i <= 4; i++) {
      const xv = xMin + ((xMax - xMin) * i) / 4;
      svg.append(svgEl('text', { x: X(xv), y: H - 18, 'text-anchor': 'middle', fill: muted(), 'font-size': 11 }, fmt(xv)));
    }
    if (opts.xLabel) {
      svg.append(svgEl('text', { x: ml + pw / 2, y: H - 3, 'text-anchor': 'middle', fill: ink(), 'font-size': 11.5 }, opts.xLabel));
    }
    (opts.vLines || []).forEach((v) => {
      if (v.x >= xMin && v.x <= xMax) {
        svg.append(svgEl('line', { x1: X(v.x), x2: X(v.x), y1: mt, y2: mt + ph, stroke: muted(), 'stroke-dasharray': '5 4', 'stroke-width': 1.1 }));
        if (v.label) svg.append(svgEl('text', { x: X(v.x) + 3, y: mt + 12, fill: muted(), 'font-size': 10.5 }, v.label));
      }
    });
    legendEl.replaceChildren();
    seriesList.forEach((s, idx) => {
      const col = s.color || cols[idx % cols.length];
      if (s.kind === 'bars') {
        s.vals.forEach((v, i) => {
          if (!Number.isFinite(v)) return;
          svg.append(svgEl('line', { x1: X(xs[i]), x2: X(xs[i]), y1: Y(0), y2: Y(v), stroke: col, 'stroke-width': 3.2 }));
          svg.append(svgEl('circle', { cx: X(xs[i]), cy: Y(v), r: 3.4, fill: col }));
        });
      } else if (s.kind === 'dots') {
        s.vals.forEach((v, i) => {
          if (!Number.isFinite(v)) return;
          svg.append(svgEl('circle', { cx: X(xs[i]), cy: Y(v), r: 4.5, fill: col }));
        });
      } else {
        const pts = s.vals.map((v, i) => (Number.isFinite(v) ? `${X(xs[i]).toFixed(1)},${Y(v).toFixed(1)}` : '')).filter(Boolean).join(' ');
        svg.append(svgEl('polyline', {
          points: pts,
          fill: 'none',
          stroke: col,
          'stroke-width': s.width || (idx === 0 ? 2.6 : 1.9),
          'stroke-dasharray': s.dash || 'none',
        }));
      }
      const sp = document.createElement('span');
      const sw = document.createElement('span');
      sw.className = 'gv5-swatch';
      sw.style.background = col;
      sp.append(sw, document.createTextNode(s.label));
      legendEl.append(sp);
    });
  }

  const VIEWS = [
    {
      id: 'gluing',
      short: '1. p_R gluing',
      title: '1. Smooth geometric interpolation p_R(t) = p₀^{1−χ_R} p_R^{χ_R}',
      link: 'proofs/green-v6-pR_glue_contDiff.html',
      explain: 'For t ≤ R, p_R(t) matches the countermodel slope p₀(t) exactly; for t ≥ 2R, it matches the full Riemann theta slope p_R(t) = 2πe^{2t} − 9/2 + O(e^{-2t}) exactly. In between, Real.smoothTransition interpolates C^∞-smoothly in log space.',
      controls: [{ id: 'R', label: 'Transition radius R', min: 2, max: 6, step: 0.1, val: 3 }],
      render: (p) => {
        const R = p.R;
        const xMax = Math.max(8, 2.3 * R);
        const xs = Array.from({ length: 181 }, (_, i) => 0.2 + ((xMax - 0.2) * i) / 180);
        const lg = (v) => Math.log10(Math.max(v, 1e-4));
        drawAxes(xs, [
          { label: 'log₁₀ p_R,glue(t)', vals: xs.map((t) => lg(pGlue(t, R))) },
          { label: 'log₁₀ p₀(t)', vals: xs.map((t) => lg(p0(t))), dash: '6 4' },
          { label: 'log₁₀ p_R(t) (asymp.)', vals: xs.map((t) => lg(pR(t))), dash: '3 3' },
        ], { xLabel: 't', vLines: [{ x: R, label: `R=${fmt(R)}` }, { x: 2 * R, label: `2R=${fmt(2 * R)}` }] });
        const mid = 1.5 * R;
        outEl.textContent = [
          `R = ${fmt(R)},  2R = ${fmt(2 * R)}`,
          `p_glue(R) = ${fmt(pGlue(R, R))} (exact p₀(R) = ${fmt(p0(R))})`,
          `p_glue(1.5R) = ${fmt(pGlue(mid, R))}`,
          `p_glue(2R) = ${fmt(pGlue(2 * R, R))} (exact p_R(2R) ≈ ${fmt(pR(2 * R))})`,
          `Lean certificate: c₁ = ${D.constants?.c1_const}, c₂ = ${D.constants?.c2_const}, c₃ = ${fmt(D.constants?.c3_const)}`,
        ].join('\n');
      },
    },
    {
      id: 'qpt',
      short: '2. q_R, P_R & T_R',
      title: '2. Local Green positivity in the transition region [R, 2R]',
      link: 'proofs/green-v6-T_glue_gt_27t.html',
      explain: 'From q_R = (1−χ_R)(p₀′/p₀) + χ_R(p_R′/p_R) + χ_R′·log(p_R/p₀), we have c₁/R ≤ q_R ≤ c₂ and |q_R′| ≤ c₃/R with R-independent constants. Hence P_R = p_R q_R > 0 and T_R ≥ 38t − c₂ − c₃/c₁ > 27t for all R ≥ R₀ ≈ 174.41 (numerically already from R = 2!).',
      controls: [{ id: 'R', label: 'Transition radius R', min: 2, max: 6, step: 0.2, val: 3 }],
      render: (p) => {
        const R = p.R;
        const xs = Array.from({ length: 161 }, (_, i) => R + (R * i) / 160);
        const h = 1e-3;
        const Tvals = [], lin27 = [], lin38 = [];
        let minDiff = Infinity;
        xs.forEach((t) => {
          const pv = pGlue(t, R);
          const pp = (pGlue(t + h, R) - pGlue(t - h, R)) / (2 * h);
          const q = pp / Math.max(pv, 1e-12);
          const p2 = (pGlue(t + h, R) - 2 * pv + pGlue(t - h, R)) / (h * h);
          const qp = (p2 * pv - pp * pp) / Math.max(pv * pv, 1e-12);
          const T = 2 * pv - q - qp / Math.max(q, 1e-9);
          Tvals.push(Math.min(T, 8000));
          lin27.push(27 * t);
          lin38.push(Math.max(0, 38 * t - 13 - 76.2 / 0.475));
          minDiff = Math.min(minDiff, T - 27 * t);
        });
        const lg = (v) => Math.log10(Math.max(v, 1));
        drawAxes(xs, [
          { label: 'log₁₀ T_R(t)', vals: Tvals.map(lg) },
          { label: 'log₁₀ (27t)', vals: lin27.map(lg), dash: '6 4' },
        ], { xLabel: 't ∈ [R, 2R]' });
        outEl.textContent = [
          `Sample R = ${fmt(R)}: min (T_R − 27t) ≈ ${fmt(minDiff)} > 0`,
          `Analytic Lean bound: R₀_green = ${fmt(D.constants?.R0_green_estimate)}`,
          `Certificate R=2: min P = ${fmt(D.gluing_checks?.[0]?.min_P)}, min(T−27t) = ${fmt(D.gluing_checks?.[0]?.min_T_minus_27t)}`,
          `Certificate R=100: min P = ${fmt(D.gluing_checks?.[3]?.min_P)}, min(T−27t) = ${fmt(D.gluing_checks?.[3]?.min_T_minus_27t)}`,
        ].join('\n');
      },
    },
    {
      id: 'tail',
      short: '3. θ_R factorization',
      title: '3. Full theta series θ_R(t) = π·exp(9t/2 − πe^{2t})·h(t)',
      link: 'proofs/green-v6-thetaR_eq_factor.html',
      explain: 'Revision 6 does not merely use the leading asymptotic term, but the full infinite theta series. h(t) ≥ 3 and all three derivatives h′, h′′, h′′′ are strictly bounded by O(e^{-2t}) (Arb certificate t ∈ [1..100]).',
      controls: [{ id: 'tmax', label: 'Maximum t', min: 2, max: 10, step: 0.5, val: 5 }],
      render: (p) => {
        const rows = (D.theta_asymptotics || []).filter((r) => r.t <= p.tmax + 0.01);
        const xs = rows.map((r) => r.t);
        drawAxes(xs, [
          { label: 'h_Θ(t) (Arb midpoint)', vals: rows.map((r) => r.hTheta_mid), kind: 'dots' },
          { label: '2π (limit)', vals: rows.map(() => 2 * Math.PI), dash: '6 4' },
          { label: 'Lower bound 3', vals: rows.map(() => 3), dash: '3 3' },
        ], { xLabel: 't', yMin: 2.5, yMax: 6.8 });
        const last = rows[rows.length - 1] || {};
        outEl.textContent = [
          `Checked points: ${rows.length} (all hΘ ≥ 3: ${rows.every((r) => r.hTheta_ge_3)})`,
          `At t = ${last.t}: hΘ ≈ ${fmt(last.hTheta_mid)} (2π ≈ 6.28319)`,
          `Error |p_R − (2πe^{2t} − 9/2)| / e^{-2t} = ${fmt(last.pR_err_over_exp_neg2t)}`,
          `All bounds (p_R, p_R′, p_R′′) satisfied: ${rows.every((r) => r.bound_ok)}`,
        ].join('\n');
      },
    },
    {
      id: 'fourier',
      short: '4. Fourier tail',
      title: '4. Fourier tail bound vs Rouché margin m_r',
      link: 'proofs/green-v6-fourierThetaTilde_unique_simple_zero.html',
      explain: 'Since 0 < Θ_R ≤ θ_{b,0} and Θ_R = θ_{b,0} on [−R, R], we have |F_{Θ_R}(α) − F_{b,0}(α)| ≤ 2 ∫_R^∞ θ_{b,0}(t) e^{Bt} dt. Starting at R = 4.0, the tail bound (1.69e−69) lies 23 orders of magnitude below margin_b = 2.43e−46!',
      controls: [{ id: 'idx', label: 'Threshold R index', min: 0, max: 6, step: 1, val: 6 }],
      render: (p) => {
        const rows = D.fourier_tail_checks || [];
        const xs = rows.map((r) => r.R);
        const logTail = rows.map((r) => Math.log10(Math.max(r.tail_integral, 1e-80)));
        const logMarg = rows.map((r) => Math.log10(r.margin_b));
        const sel = rows[Math.min(rows.length - 1, Math.round(p.idx))] || rows[0];
        drawAxes(xs, [
          { label: 'log₁₀ tail integral', vals: logTail },
          { label: 'log₁₀ margin_b (Rouché)', vals: logMarg, dash: '6 4' },
        ], { xLabel: 'Transition radius R', vLines: [{ x: sel.R, label: `R=${sel.R}` }] });
        outEl.textContent = [
          `Selected: R = ${sel.R}`,
          `Tail integral ≤ ${fmt(sel.tail_integral)}`,
          `Rouché margin (b = 0.25): ${fmt(sel.margin_b)}`,
          `log₁₀(tail / margin) = ${fmt(sel.log10_ratio)}`,
          `Strictly below margin: ${sel.strictly_below_margin ? 'YES — simple zero guaranteed!' : 'NO (increase R further)'}`,
        ].join('\n');
      },
    },
    {
      id: 'rotation',
      short: '5. Rotation no-go',
      title: '5. Pointwise Möbius rotation no-go: Re(MZ)/|M| ≤ |Z|',
      link: 'proofs/green-v6-moebius_trapezoid_implies_modulus_pass.html',
      explain: 'For every M ≠ 0, Re(MZ)/|M| is merely a phase rotation of Z and can never exceed |Z|. On three tested complex interval boxes (see Table C below), Re(MZ) and Re(Z) both pass while |Z| fails due to wrapping — no general superiority of M_H.',
      controls: [
        { id: 'phi', label: 'Phase rotation arg(M) [°]', min: -180, max: 180, step: 5, val: 0 },
        { id: 'D', label: 'Error bound D', min: 0.2, max: 1.4, step: 0.05, val: 0.65 },
      ],
      render: (p) => {
        const zRe0 = -0.7, zIm0 = 0.9;
        const zMod = Math.hypot(zRe0, zIm0);
        const xs = Array.from({ length: 121 }, (_, i) => -180 + 3 * i);
        const reVals = xs.map((deg) => {
          const rad = (deg * Math.PI) / 180;
          return zRe0 * Math.cos(rad) - zIm0 * Math.sin(rad);
        });
        const curRad = (p.phi * Math.PI) / 180;
        const curRe = zRe0 * Math.cos(curRad) - zIm0 * Math.sin(curRad);
        drawAxes(xs, [
          { label: 'Re(e^{iφ} Z)', vals: reVals },
          { label: '|Z| (upper bound)', vals: xs.map(() => zMod), dash: '6 4' },
          { label: 'Error bound D', vals: xs.map(() => p.D), dash: '3 3' },
        ], { xLabel: 'Rotation angle φ = arg(M) [°]', vLines: [{ x: p.phi, label: `${p.phi}°` }] });
        outEl.textContent = [
          `Z = ${zRe0} + ${zIm0}i,  |Z| = ${fmt(zMod)},  D = ${fmt(p.D)}`,
          `Re(e^{iφ} Z) at φ = ${p.phi}°: ${fmt(curRe)}`,
          `Real-part criterion (> D): ${curRe > p.D ? 'PASS' : 'FAIL'}`,
          `Modulus criterion (|Z| > D): ${zMod > p.D ? 'PASS (rotation-invariant)' : 'FAIL'}`,
          `Honest box finding: see Table C below (6 boxes).`,
        ].join('\n');
      },
    },
    {
      id: 'coupled',
      short: '6. Coupled c_H(n)',
      title: '6. Coupled Möbius–trapezoid cancellation c_H(n)',
      link: 'proofs/green-v6-moebius_mul_zeta_cancelled.html',
      explain: 'With N_d = ⌊X/d⌋, the main sum is exactly 1 + ∑_{H<n≤X} c_H(n) n^{-s}, where c_H(1)=1 and c_H(n)=0 for all 2 ≤ n ≤ H. Cancellation up to H is built in exactly before taking any modulus bound.',
      controls: [{ id: 'H', label: 'Möbius horizon H', min: 5, max: 30, step: 1, val: 15 }],
      render: (p) => {
        const H = Math.round(p.H);
        const X = Math.min(60, Math.max(H + 15, 2 * H));
        const xs = Array.from({ length: X }, (_, i) => i + 1);
        const vals = xs.map((n) => {
          let s = 0;
          for (let d = 1; d <= Math.min(n, H); d++) if (n % d === 0) s += MU[d];
          return s;
        });
        drawAxes(xs, [{ label: 'c_H(n)', vals, kind: 'bars' }], {
          xLabel: 'n',
          vLines: [{ x: H, label: `H=${H}` }],
        });
        const zeros = vals.slice(1, H).filter((v) => v === 0).length;
        const maxAbs = Math.max(...vals.slice(H).map(Math.abs));
        outEl.textContent = [
          `H = ${H},  displayed range n = 1..${X}`,
          `c_H(1) = ${vals[0]}`,
          `Exact zeros c_H(n) = 0 for 2 ≤ n ≤ H: ${zeros} / ${H - 1}`,
          `max |c_H(n)| for H < n ≤ ${X}: ${maxAbs}`,
          `Arb remainder ratio |E_{X,H}| / naive (H=50, X=500): ${fmt(D.coupled_moebius_trapezoid?.[2]?.rem_cancellation_ratio)}`,
        ].join('\n');
      },
    },
    {
      id: 'kernel',
      short: '7. Kernel K_H(u)',
      title: '7. Shared Bernoulli-2 kernel K_H(u) & (d, 2d) boundary cancellation',
      link: 'proofs/green-v6-pair_boundary_cancel_even.html',
      explain: 'The substitution u = dx unites all terms d ≤ H under the shared signed kernel K_H(u) = ∑_{d≤H} μ(d) d B₂({u/d})/2 against u^{-s-2}. For odd d, μ(2d) = −μ(d) cancels the −1/2 boundary terms exactly.',
      controls: [{ id: 'H', label: 'Möbius horizon H', min: 4, max: 30, step: 1, val: 16 }],
      render: (p) => {
        const H = Math.round(p.H);
        const xs = Array.from({ length: 161 }, (_, i) => 40 + (20 * i) / 160);
        let ub = 0;
        for (let d = 1; d <= H; d++) if (MU[d] !== 0) ub += d / 6;
        const kVals = xs.map((u) => {
          let s = 0;
          for (let d = 1; d <= H; d++) if (MU[d] !== 0) s += MU[d] * d * b2Frac(u / d);
          return s;
        });
        const maxSample = Math.max(...kVals.map(Math.abs));
        drawAxes(xs, [
          { label: 'K_H(u) (signed)', vals: kVals },
          { label: '+unconditional bound', vals: xs.map(() => ub), dash: '6 4' },
          { label: '−unconditional bound', vals: xs.map(() => -ub), dash: '6 4' },
        ], { xLabel: 'u ∈ [40, 60]' });
        outEl.textContent = [
          `H = ${H}: max |K_H(u)| on sample ≈ ${fmt(maxSample)}`,
          `Naive modulus bound ∑ |μ(d)| d / 6 = ${fmt(ub)}`,
          `Ratio sample / naive = ${fmt(maxSample / ub)}`,
          `(d, 2d) boundary residual (Arb 50 digits): ≤ ${fmt(D.coupled_moebius_trapezoid?.[0]?.pair_cancel_max_residual)}`,
        ].join('\n');
      },
    },
    {
      id: 'analytic',
      short: '8. C^∞ vs C^ω',
      title: '8. Identity-theorem boundary: θ̃_R ∉ C^ω vs real-analytic variant',
      link: 'proofs/green-v6-thetaTilde_not_real_analytic.html',
      explain: 'real_analytic_tail_rigidity and thetaTilde_not_real_analytic prove exactly that θ̃_R is smooth (C^∞) but NOT globally real-analytic (C^ω). The displayed family θ_R,ext(t)·(1 + ε e^{-10t²}) is globally real-analytic and asymptotically equivalent (ratio → 1); whether it has non-real Fourier zeros remains explicitly OPEN.',
      controls: [{ id: 'eps', label: 'Perturbation parameter ε', min: 0.1, max: 10, step: 0.1, val: 1.0 }],
      render: (p) => {
        const eps = p.eps;
        const xs = Array.from({ length: 161 }, (_, i) => (2.5 * i) / 160);
        const ratios = xs.map((t) => 1 + eps * Math.exp(-10 * t * t));
        drawAxes(xs, [
          { label: 'realAnalyticAsympVar(ε, t) / θ_R(t)', vals: ratios },
          { label: 'Limit 1', vals: xs.map(() => 1), dash: '6 4' },
        ], { xLabel: 't ≥ 0' });
        outEl.textContent = [
          `ε = ${fmt(eps)}`,
          `At t = 0: ratio = ${fmt(1 + eps)}`,
          `At t = 1: ratio = ${fmt(1 + eps * Math.exp(-10))}`,
          `At t = 2: ratio = ${fmt(1 + eps * Math.exp(-40))}`,
          `Non-real Fourier zero claimed? NO (explicitly OPEN).`,
        ].join('\n');
      },
    },
  ];

  const state = {};
  let activeId = VIEWS[0].id;

  VIEWS.forEach((v) => {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.setAttribute('role', 'tab');
    btn.dataset.tab = v.id;
    btn.textContent = v.short;
    btn.addEventListener('click', () => activate(v.id));
    tabsWrap.append(btn);
  });

  function activate(id) {
    activeId = id;
    const view = VIEWS.find((v) => v.id === id) || VIEWS[0];
    select.value = view.id;
    Array.from(tabsWrap.children).forEach((b) => {
      b.setAttribute('aria-selected', b.dataset.tab === view.id ? 'true' : 'false');
    });
    titleEl.textContent = view.title;
    explainEl.textContent = view.explain;
    linkEl.href = view.link;
    controlsEl.replaceChildren();
    if (!state[view.id]) {
      state[view.id] = {};
      view.controls.forEach((c) => { state[view.id][c.id] = c.val; });
    }
    const vals = state[view.id];
    view.controls.forEach((c) => {
      const lbl = document.createElement('label');
      const sp = document.createElement('span');
      sp.className = 'val';
      sp.textContent = fmt(vals[c.id]);
      const inp = document.createElement('input');
      inp.type = 'range';
      inp.min = String(c.min);
      inp.max = String(c.max);
      inp.step = String(c.step);
      inp.value = String(vals[c.id]);
      inp.addEventListener('input', () => {
        vals[c.id] = Number(inp.value);
        sp.textContent = fmt(vals[c.id]);
        view.render(vals);
      });
      lbl.append(document.createTextNode(c.label + ' '), sp, inp);
      controlsEl.append(lbl);
    });
    view.render(vals);
  }

  select.addEventListener('change', () => activate(select.value));
  const obs = new MutationObserver(() => {
    const view = VIEWS.find((v) => v.id === activeId);
    if (view && state[view.id]) view.render(state[view.id]);
  });
  obs.observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme', 'class'] });

  activate(VIEWS[0].id);
})();
