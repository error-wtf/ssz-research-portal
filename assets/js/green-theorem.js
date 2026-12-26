/* Interactive Proof Player & theorem-specific SVG plots for individual Green V5 / V6 pages */
(() => {
  'use strict';

  const fmt = (v) => {
    if (!Number.isFinite(v)) return String(v);
    const av = Math.abs(v);
    if (av !== 0 && (av >= 1e5 || av < 1e-3)) return v.toExponential(3);
    return Number(v.toPrecision(5)).toString();
  };

  const smoothChi = (u) => {
    if (u <= 0) return 0;
    if (u >= 1) return 1;
    const f = Math.exp(-1 / u);
    const g = Math.exp(-1 / (1 - u));
    return f / (f + g);
  };
  const p0Fn = (t, b = 0.25) => {
    const c = Math.exp(-1 / 40) / Math.cosh(b / 20);
    return 20 * t - (c * Math.sinh(t)) / (1 + c * Math.cosh(t));
  };
  const p0Prime = (t, b = 0.25) => {
    const c = Math.exp(-1 / 40) / Math.cosh(b / 20);
    const d = 1 + c * Math.cosh(t);
    return 20 - (c * (Math.cosh(t) + c)) / (d * d);
  };
  const pRAsymp = (t) => 2 * Math.PI * Math.exp(2 * t) - 4.5;
  const pRPrimeAsymp = (t) => 4 * Math.PI * Math.exp(2 * t);
  const pGlue = (t, R, b = 0.25) => {
    if (t <= R) return p0Fn(t, b);
    if (t >= 2 * R) return pRAsymp(t);
    const chi = smoothChi((t - R) / R);
    return Math.exp((1 - chi) * Math.log(p0Fn(t, b)) + chi * Math.log(Math.max(pRAsymp(t), 1e-9)));
  };
  const b2Frac = (y) => {
    const f = y - Math.floor(y);
    return f * f - f + 1 / 6;
  };
  const muSieve = (n) => {
    const mu = new Int8Array(n + 1).fill(1);
    const spf = new Int32Array(n + 1);
    mu[0] = 0;
    for (let i = 2; i <= n; i++) {
      if (spf[i] === 0) {
        for (let j = i; j <= n; j += i) {
          if (spf[j] === 0) spf[j] = i;
          mu[j] = (j % (i * i) === 0) ? 0 : -mu[j];
        }
      }
    }
    return mu;
  };
  const MU = muSieve(200);
  const bernPoly = (x) => {
    const u = 0.25;
    const f = 10 * x * (1 - x) * (1 - x);
    const fp = 10 * (1 - x) * (1 - 3 * x);
    return (1 + u * f) * (27 * x - 4) + fp - 11 * u * f * f;
  };

  const COLORS = ['#2563eb', '#dc2626', '#059669', '#d97706'];
  const COLORS_DARK = ['#60a5fa', '#f87171', '#34d399', '#fbbf24'];
  const isDark = () => {
    const t = document.documentElement.getAttribute('data-theme');
    return t === 'dark' || document.documentElement.classList.contains('dark');
  };
  const palette = () => (isDark() ? COLORS_DARK : COLORS);
  const ink = () => (isDark() ? '#e2e8f0' : '#0f172a');
  const muted = () => (isDark() ? '#94a3b8' : '#475569');
  const grid = () => (isDark() ? 'rgba(148,163,184,0.2)' : 'rgba(15,23,42,0.12)');

  const svgEl = (tag, attrs, text) => {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, String(v));
    if (text !== undefined) el.textContent = text;
    return el;
  };

  // Evaluate plot specification { mode, xMin, xMax, xLabel, seriesLabels, paramLabel } at parameter p and sample x
  function evalSeries(spec, x, p, p2) {
    const b = p2 !== undefined ? p2 : 0.25;
    switch (spec.mode) {
      case 'orientation_flux': {
        const E = (u) => 1 - Math.exp(-p * u);
        return [E(x), -E(x), 2 * E(x)];
      }
      case 'boundary_decay': {
        const beta = Math.max(0.05, Math.min(0.5, p));
        return [Math.exp(-2 * beta * x), Math.exp(-2 * beta * x) * (1 + 1 / (9 - beta)), Math.exp(-4 * x)];
      }
      case 'herm_schur': {
        const a = 2 * Math.max(0.05, p);
        const c = (1 + x) * 2;
        const bNorm = 1.2 * x;
        return [a * c - bNorm * bNorm, a * c, bNorm * bNorm];
      }
      case 'double_exp_profile': {
        const c = Math.exp(-1 / 40) / Math.cosh(b / 20);
        const l0 = -10 * x * x + Math.log(1 + c * Math.cosh(x));
        const ld = l0 - p * Math.cosh(2 * x);
        return [ld, l0, -p * Math.cosh(2 * x)];
      }
      case 'log_term_bounds': {
        const c = Math.exp(-1 / 40) / Math.cosh(p / 20);
        const d = 1 + c * Math.cosh(x);
        const lp = (c * Math.sinh(x)) / d;
        const lpp = (c * (Math.cosh(x) + c)) / (d * d);
        const lppp = (c * Math.sinh(x) * (1 - c * c - 2 * c * Math.cosh(x))) / (d * d * d);
        return [lpp, lppp, 6];
      }
      case 'P_and_T': {
        const d = p;
        const c = Math.exp(-1 / 40) / Math.cosh(0.25 / 20);
        const den = 1 + c * Math.cosh(x);
        const P = 20 + 4 * d * Math.cosh(2 * x) - (c * (Math.cosh(x) + c)) / (den * den);
        const fp = 20 * x + 2 * d * Math.sinh(2 * x) - (c * Math.sinh(x)) / den;
        const fppp = 8 * d * Math.sinh(2 * x) - (c * Math.sinh(x) * (1 - c * c - 2 * c * Math.cosh(x))) / (den * den * den);
        const T = 2 * fp - fppp / P;
        return [P, T, 27 * x];
      }
      case 'bernstein_poly': {
        const u = Math.max(0, Math.min(0.25, p));
        const f = 10 * x * (1 - x) * (1 - x);
        const fp = 10 * (1 - x) * (1 - 3 * x);
        const H = (1 + u * f) * (27 * x - 4) + fp - 11 * u * f * f;
        return [H, bernPoly(x), 0];
      }
      case 'gaussian_zero': {
        const bb = Math.max(0.05, Math.min(0.49, p));
        const val = 1 + Math.cos(x / 20) / Math.cosh(bb / 20);
        const env = Math.sqrt(Math.PI / 10) * Math.exp(-(x * x) / 40);
        return [val, 1 + Math.cos(Math.PI + x / 20) / Math.cosh(bb / 20), env * 1e42];
      }
      case 'laguerre_diag': {
        const bb = Math.max(0.05, Math.min(0.49, p));
        const ch = Math.cosh(bb / 20);
        const F = (a) => Math.sqrt(Math.PI / 10) * Math.exp(-a * a / 40) * (1 + Math.cos(a / 20) / ch);
        const h = 1e-3;
        const f0 = F(x), fp = (F(x + h) - F(x - h)) / (2 * h), fpp = (F(x + h) - 2 * f0 + F(x - h)) / (h * h);
        const L = (fp * fp - f0 * fpp) / (Math.max(f0 * f0, 1e-300));
        return [L, 0];
      }
      case 'rouche_pert': {
        const d = Math.max(0, p);
        const KB = 3.8;
        const r = Math.min(0.45, Math.max(0.02, 0.2));
        const marg = Math.abs(Math.cos(x / 20) / Math.cosh(0.25 / 20));
        return [d * KB, 0.1 * r + 0.05 * marg, d * 4];
      }
      case 'trapezoid_err': {
        const sig = Math.max(0.5, Math.min(1.5, p));
        const N = Math.max(1, Math.round(x));
        const sMod = Math.hypot(sig, 14.134725) * Math.hypot(sig + 1, 14.134725);
        return [sMod / (8 * (sig + 1) * Math.pow(N, sig + 1)), 1 / Math.pow(N, sig), 0.1];
      }
      case 'theta_dichotomy': {
        const d = Math.max(0, p);
        const logRatio = (Math.PI - d) * Math.exp(2 * x) - 10 * x * x - 3.5 * x;
        return [Math.max(-80, Math.min(120, logRatio / Math.LN10)), 0];
      }
      case 'rotation_nogo': {
        const phi = p * Math.PI / 180;
        const zMod = 1.0 + 0.3 * Math.sin(0.2 * x);
        const zRe = zMod * Math.cos(x * Math.PI / 180 + phi);
        return [zRe, zMod, 0.55];
      }
      case 'coupled_cH': {
        const H = Math.max(2, Math.round(p));
        const n = Math.max(1, Math.round(x));
        let s = 0;
        for (let d = 1; d <= Math.min(n, H); d++) if (n % d === 0) s += MU[d];
        return [s, 0];
      }
      case 'coupled_rem_bound': {
        const H = Math.max(2, Math.round(p));
        const sig = 0.6;
        const X = Math.max(H + 1, x);
        let sum = 0;
        for (let d = 1; d <= H; d++) {
          if (MU[d] === 0) continue;
          const Nd = Math.floor(X / d);
          if (Nd >= 1) sum += Math.pow(d, -sig) * Math.pow(Nd, -sig - 1);
        }
        return [Math.log10(Math.max(sum, 1e-18)), Math.log10(Math.max(sum * 0.015, 1e-18)), 0];
      }
      case 'bernoulli_kernel': {
        const H = Math.max(2, Math.round(p));
        let k = 0, ub = 0;
        for (let d = 1; d <= H; d++) {
          if (MU[d] === 0) continue;
          k += MU[d] * d * b2Frac(x / d);
          ub += d / 6;
        }
        return [k, ub, -ub];
      }
      case 'theta_tail_factor': {
        const hBound = 2 * Math.PI + 645120 * Math.exp(-2 * Math.max(0, x));
        const lead = 2 * Math.PI;
        return [Math.log10(hBound), Math.log10(lead), Math.log10(Math.max(hBound - lead, 1e-18)) + p * 0];
      }
      case 'log_slope_glue': {
        const R = Math.max(2, p);
        return [Math.log10(Math.max(pGlue(x, R), 1e-6)), Math.log10(Math.max(p0Fn(x), 1e-6)), Math.log10(Math.max(pRAsymp(x), 1e-6))];
      }
      case 'glued_q_and_T': {
        const R = Math.max(2, p);
        const h = 1e-3;
        const pv = pGlue(x, R);
        const pp = (pGlue(x + h, R) - pGlue(x - h, R)) / (2 * h);
        const q = pp / Math.max(pv, 1e-12);
        const p2v = (pGlue(x + h, R) - 2 * pv + pGlue(x - h, R)) / (h * h);
        const qp = (p2v * pv - pp * pp) / Math.max(pv * pv, 1e-12);
        const T = 2 * pv - q - qp / Math.max(q, 1e-9);
        return [T, 27 * x, 38 * x - 175];
      }
      case 'exact_tail_diff': {
        const R = Math.max(1.5, p);
        const diff = Math.abs(x) < R ? 0 : Math.abs(x) >= 2 * R ? 0 : Math.exp(-0.5 * (x - R) * (x - R) * 2) * smoothChi((Math.abs(x) - R) / R);
        const gauss = Math.exp(-10 * x * x * 0.05);
        return [diff, gauss * 0.1, 0];
      }
      case 'analytic_asymp': {
        const eps = Math.max(0, p);
        return [1 + eps * Math.exp(-10 * x * x), 1];
      }
      default:
        return [Math.sin(x + p), Math.cos(x + p)];
    }
  }

  function initWidget(root) {
    const svg = root.querySelector('svg[data-gv-plot]');
    if (!svg) return;
    const spec = JSON.parse(svg.dataset.gvPlot);
    const inputs = Array.from(root.querySelectorAll('input[type="range"]'));
    const out = root.querySelector('[data-gv-out]');
    const legend = root.querySelector('[data-gv-legend]');
    const resetBtn = root.querySelector('[data-gv-reset]');

    const renderLegend = () => {
      if (!legend) return;
      legend.replaceChildren();
      const cols = palette();
      (spec.seriesLabels || []).forEach((lbl, i) => {
        const sp = document.createElement('span');
        const sw = document.createElement('span');
        sw.className = 'gv5-swatch';
        sw.style.background = cols[i % cols.length];
        sp.append(sw, document.createTextNode(lbl));
        legend.append(sp);
      });
    };

    const draw = () => {
      const vals = inputs.map((el) => Number(el.value));
      inputs.forEach((el) => {
        const span = el.closest('label')?.querySelector('.val');
        if (span) span.textContent = fmt(Number(el.value));
      });
      const p1 = vals.length > 0 ? vals[0] : (spec.defaultP ?? 1);
      const p2 = vals.length > 1 ? vals[1] : undefined;
      const xMin = spec.xMin ?? 0;
      const xMax = spec.xMax ?? 10;
      const N = spec.discrete ? Math.max(2, Math.round(xMax - xMin)) : 180;
      const xs = Array.from({ length: N + 1 }, (_, i) => xMin + ((xMax - xMin) * i) / N);
      const rows = xs.map((x) => evalSeries(spec, x, p1, p2));
      const flat = rows.flat().filter(Number.isFinite);
      let yLo = Math.min(...flat);
      let yHi = Math.max(...flat);
      if (yLo === yHi) { yLo -= 1; yHi += 1; }
      const pad = (yHi - yLo) * 0.08;
      yLo -= pad; yHi += pad;
      const W = 600, H = 270, ml = 62, mr = 18, mt = 18, mb = 38;
      const pw = W - ml - mr, ph = H - mt - mb;
      const X = (x) => ml + (pw * (x - xMin)) / (xMax - xMin || 1);
      const Y = (y) => mt + ph - (ph * (y - yLo)) / (yHi - yLo || 1);
      const cols = palette();

      svg.replaceChildren();
      renderLegend();
      for (let i = 0; i <= 4; i++) {
        const yv = yLo + ((yHi - yLo) * i) / 4;
        const yp = Y(yv);
        svg.append(svgEl('line', { x1: ml, x2: W - mr, y1: yp, y2: yp, stroke: grid(), 'stroke-width': 1 }));
        svg.append(svgEl('text', { x: ml - 8, y: yp + 4, 'text-anchor': 'end', fill: muted(), 'font-size': 11 }, fmt(yv)));
      }
      if (yLo < 0 && yHi > 0) {
        svg.append(svgEl('line', { x1: ml, x2: W - mr, y1: Y(0), y2: Y(0), stroke: muted(), 'stroke-width': 1.1, 'stroke-dasharray': '4 3' }));
      }
      for (let i = 0; i <= 4; i++) {
        const xv = xMin + ((xMax - xMin) * i) / 4;
        svg.append(svgEl('text', { x: X(xv), y: H - 16, 'text-anchor': 'middle', fill: muted(), 'font-size': 11 }, fmt(xv)));
      }
      if (spec.xLabel) {
        svg.append(svgEl('text', { x: ml + pw / 2, y: H - 2, 'text-anchor': 'middle', fill: ink(), 'font-size': 11.5 }, spec.xLabel));
      }
      const nSeries = rows[0]?.length || 0;
      for (let s = 0; s < nSeries; s++) {
        if (spec.discrete) {
          rows.forEach((r, i) => {
            if (!Number.isFinite(r[s])) return;
            if (s === 0) {
              const y0 = Y(0), yv = Y(r[s]);
              svg.append(svgEl('line', { x1: X(xs[i]), x2: X(xs[i]), y1: y0, y2: yv, stroke: cols[s % cols.length], 'stroke-width': 3 }));
              svg.append(svgEl('circle', { cx: X(xs[i]), cy: yv, r: 3.5, fill: cols[s % cols.length] }));
            }
          });
        } else {
          const pts = rows.map((r, i) => (Number.isFinite(r[s]) ? `${X(xs[i]).toFixed(1)},${Y(r[s]).toFixed(1)}` : '')).filter(Boolean).join(' ');
          svg.append(svgEl('polyline', {
            points: pts,
            fill: 'none',
            stroke: cols[s % cols.length],
            'stroke-width': s === 0 ? 2.6 : 1.9,
            'stroke-dasharray': s === 1 ? '6 4' : s === 2 ? '3 3' : 'none',
          }));
        }
      }
      if (spec.mode === 'log_slope_glue' || spec.mode === 'glued_q_and_T' || spec.mode === 'exact_tail_diff') {
        [p1, 2 * p1].forEach((xv) => {
          if (xv >= xMin && xv <= xMax) {
            svg.append(svgEl('line', { x1: X(xv), x2: X(xv), y1: mt, y2: mt + ph, stroke: muted(), 'stroke-dasharray': '5 4', 'stroke-width': 1 }));
          }
        });
      }
      const probeX = spec.probeX !== undefined ? spec.probeX : (xMin + xMax) / 2;
      const pv = evalSeries(spec, probeX, p1, p2);
      if (out) {
        const lines = [`Parameter: ${spec.paramLabel || 'p'} = ${fmt(p1)}`];
        if (p2 !== undefined) lines[0] += `, ${spec.param2Label || 'p₂'} = ${fmt(p2)}`;
        lines.push(`Auswertung bei ${spec.xLabel || 'x'} = ${fmt(probeX)}:`);
        (spec.seriesLabels || []).forEach((lbl, i) => {
          if (pv[i] !== undefined) lines.push(`  ${lbl}: ${fmt(pv[i])}`);
        });
        out.textContent = lines.join('\n');
      }
    };

    inputs.forEach((el) => el.addEventListener('input', draw));
    if (resetBtn) {
      resetBtn.addEventListener('click', () => {
        inputs.forEach((el) => { el.value = el.defaultValue; });
        draw();
      });
    }
    const obs = new MutationObserver(draw);
    obs.observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme', 'class'] });
    draw();
  }

  function initPlayer(root) {
    const steps = Array.from(root.querySelectorAll('[data-gv-step]'));
    if (!steps.length) return;
    const prev = root.querySelector('[data-gv-prev]');
    const next = root.querySelector('[data-gv-next]');
    const dotsWrap = root.querySelector('[data-gv-dots]');
    const counter = root.querySelector('[data-gv-counter]');
    let idx = 0;

    if (dotsWrap) {
      dotsWrap.replaceChildren();
      steps.forEach((_, i) => {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.textContent = String(i + 1);
        btn.setAttribute('aria-label', `Schritt ${i + 1}`);
        btn.addEventListener('click', () => show(i));
        dotsWrap.append(btn);
      });
    }

    const show = (i) => {
      idx = Math.max(0, Math.min(steps.length - 1, i));
      steps.forEach((el, j) => { el.hidden = j !== idx; });
      if (prev) prev.disabled = idx === 0;
      if (next) next.disabled = idx === steps.length - 1;
      if (counter) counter.textContent = `Schritt ${idx + 1} / ${steps.length}`;
      if (dotsWrap) {
        Array.from(dotsWrap.children).forEach((b, j) => {
          if (j === idx) b.setAttribute('aria-current', 'step');
          else b.removeAttribute('aria-current');
        });
      }
    };

    if (prev) prev.addEventListener('click', () => show(idx - 1));
    if (next) next.addEventListener('click', () => show(idx + 1));
    show(0);
  }

  document.addEventListener('DOMContentLoaded', () => {
    document.querySelectorAll('[data-gv-viz]').forEach(initWidget);
    document.querySelectorAll('[data-gv-player]').forEach(initPlayer);
  });
})();
