/* Interactive Proof Player & theorem-specific SVG plots for individual Revision 7 pages */
(() => {
  'use strict';

  const fmt = (v) => {
    if (!Number.isFinite(v)) return String(v);
    const av = Math.abs(v);
    if (av !== 0 && (av >= 1e5 || av < 1e-3)) return v.toExponential(3);
    return Number(v.toPrecision(5)).toString();
  };

  const frac = (x) => x - Math.floor(x);
  const kCore = (x) => { const r = frac(x); return r * (1 - r) / 2; };
  const kDeriv = (x) => 0.5 - frac(x);
  const primP = (x) => { const r = frac(x); return -r * (1 - r) * (1 - 2 * r) / 12; };
  const distInt = (x) => { const r = frac(x); return Math.min(r, 1 - r); };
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
  const MU = muSieve(260);
  const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; };
  const jordanJ2 = (n) => {
    let res = n * n, tmp = n;
    for (let p = 2; p * p <= tmp; p++) {
      if (tmp % p === 0) {
        while (tmp % p === 0) tmp = Math.floor(tmp / p);
        res = Math.round(res * (1 - 1 / (p * p)));
      }
    }
    if (tmp > 1) res = Math.round(res * (1 - 1 / (tmp * tmp)));
    return res;
  };
  const cH = (H, n) => {
    let s = 0;
    for (let d = 1; d <= Math.min(H, n); d++) if (n % d === 0) s += MU[d];
    return s;
  };
  const KH = (H, u) => {
    let s = 0;
    for (let d = 1; d <= H; d++) s += MU[d] * d * kCore(u / d);
    return s;
  };
  const KHDeriv = (H, u) => {
    let s = 0;
    for (let d = 1; d <= H; d++) s += MU[d] * kDeriv(u / d);
    return s;
  };
  const bspline3 = (u) => {
    const x = Math.abs(u);
    if (x <= 1) return (4 - 6 * x * x + 3 * x * x * x) / 6;
    if (x <= 2) return Math.pow(2 - x, 3) / 6;
    return 0;
  };
  const hGen = (t) => {
    const e2 = Math.exp(2 * t);
    return Math.PI * Math.exp(2.5 * t) * (2 * Math.PI * e2 - 3) * Math.exp(-Math.PI * e2);
  };
  const thetaR = (t, nmax = 10) => {
    let s = 0;
    for (let n = 1; n <= nmax; n++) s += hGen(t + Math.log(n)) / Math.sqrt(n);
    return s;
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

  function evalSeries(spec, x, p) {
    switch (spec.mode) {
      case 'kcore_kernel': {
        const H = Math.max(1, Math.round(p));
        return [kCore(x), kDeriv(x) * 0.25, KH(H, x) / Math.max(1, H)];
      }
      case 'moebius_seam': {
        const H = Math.max(4, Math.round(p));
        const n = Math.max(1, Math.min(2 * H + 8, Math.round(x * (2 * H + 8))));
        return [cH(H, n), -MU[n], n <= H && n >= 2 ? 0 : NaN];
      }
      case 'a11_window': {
        const X = Math.max(10, Math.round(p));
        const H = Math.floor(X);
        const u = x * X;
        const w = (x >= 1.2 && x < 1.5) ? 1 : (x >= 1.5 && x < 1.875 ? -1 : 0);
        return [w, KHDeriv(H, u) / Math.sqrt(H), 0];
      }
      case 'bernoulli_prim': {
        const H = Math.max(2, Math.round(p));
        let qh = 0;
        for (let d = 1; d <= H; d++) qh += MU[d] * d * d * primP(x / d);
        return [primP(x), 1 / 48, qh / Math.pow(H, 3)];
      }
      case 'rem_gain': {
        const H = Math.max(4, Math.round(p));
        const X = Math.max(H + 1, x);
        const sig = 0.75;
        const naive = (H * (H + 1)) / (16 * (sig + 1) * Math.pow(X, sig + 1));
        const imp = (Math.pow(H, 3)) / (48 * Math.pow(X, sig + 2)) * (1 + Math.hypot(sig + 2, 14.134725) / (sig + 2));
        return [Math.log10(naive), Math.log10(imp), Math.log10(naive / imp)];
      }
      case 'prime_channel': {
        const pv = Math.max(2, Math.round(p));
        return [kCore(pv * x) - pv * kCore(x), -distInt(x) * distInt(x), 0];
      }
      case 'gcd_corr': {
        const e = Math.max(1, Math.round(p));
        const d = Math.max(1, Math.round(x));
        const g = gcd(d, e);
        return [(g * g) / (12 * d * e), (g ** 4) / (720 * d * d * e * e) * 100, jordanJ2(d) / (12 * d * d)];
      }
      case 'bspline_mellin': {
        const sig = Math.max(0.51, Math.min(0.99, p));
        const d = Math.log(1.25) / 8;
        const t = x;
        const zr = d * (sig - 1), zi = d * t;
        const er = Math.exp(zr), em = Math.exp(-zr);
        const sr = 0.5 * (er - em) * Math.cos(zi);
        const si = 0.5 * (er + em) * Math.sin(zi);
        const sincAbs = Math.hypot(sr, si) / Math.max(1e-9, Math.hypot(zr, zi));
        const wAbs = Math.hypot(sig, t) * Math.hypot(sig - 1, t) * Math.pow(1.5, sig - 1) * Math.pow(sincAbs, 4);
        return [Math.log10(Math.max(1e-9, wAbs)), bspline3((t - 15) / 5), 0];
      }
      case 'theta_inversion': {
        const H = Math.max(1, Math.round(p));
        let hH = 0;
        for (let d = 1; d <= H; d++) hH += MU[d] * thetaR(x + Math.log(d), 8) / Math.sqrt(d);
        return [hGen(x), hH, hGen(x) - hH];
      }
      default: {
        const H = Math.max(2, Math.round(p));
        return [kCore(x), KHDeriv(H, x) / Math.max(1, H), 0];
      }
    }
  }

  function renderPlot(fig, spec, param) {
    const svg = fig.querySelector('svg');
    if (!svg) return;
    svg.innerHTML = '';
    const W = 560, H = 260, padL = 54, padR = 16, padT = 18, padB = 34;
    const iw = W - padL - padR, ih = H - padT - padB;
    const nS = spec.samples || 140;
    const xs = [], series = spec.seriesLabels.map(() => []);
    let yMin = Infinity, yMax = -Infinity;
    for (let i = 0; i <= nS; i++) {
      const x = spec.xMin + (spec.xMax - spec.xMin) * (i / nS);
      xs.push(x);
      const vals = evalSeries(spec, x, param);
      for (let s = 0; s < series.length; s++) {
        const v = vals[s];
        series[s].push(v);
        if (Number.isFinite(v)) { yMin = Math.min(yMin, v); yMax = Math.max(yMax, v); }
      }
    }
    if (!Number.isFinite(yMin) || !Number.isFinite(yMax)) { yMin = -1; yMax = 1; }
    if (Math.abs(yMax - yMin) < 1e-12) { yMin -= 1; yMax += 1; }
    const padY = (yMax - yMin) * 0.08;
    yMin -= padY; yMax += padY;
    const sx = (x) => padL + ((x - spec.xMin) / (spec.xMax - spec.xMin)) * iw;
    const sy = (y) => padT + (1 - (y - yMin) / (yMax - yMin)) * ih;

    for (let i = 0; i <= 4; i++) {
      const y = yMin + (yMax - yMin) * (i / 4);
      svg.appendChild(svgEl('line', { x1: padL, x2: W - padR, y1: sy(y), y2: sy(y), stroke: grid(), 'stroke-width': 1 }));
      svg.appendChild(svgEl('text', { x: padL - 6, y: sy(y) + 4, 'text-anchor': 'end', fill: muted(), 'font-size': 10 }, fmt(y)));
    }
    for (let i = 0; i <= 4; i++) {
      const x = spec.xMin + (spec.xMax - spec.xMin) * (i / 4);
      svg.appendChild(svgEl('line', { x1: sx(x), x2: sx(x), y1: padT, y2: H - padB, stroke: grid(), 'stroke-width': 1 }));
      svg.appendChild(svgEl('text', { x: sx(x), y: H - padB + 14, 'text-anchor': 'middle', fill: muted(), 'font-size': 10 }, fmt(x)));
    }
    svg.appendChild(svgEl('line', { x1: padL, x2: W - padR, y1: H - padB, y2: H - padB, stroke: ink(), 'stroke-width': 1.2 }));
    svg.appendChild(svgEl('line', { x1: padL, x2: padL, y1: padT, y2: H - padB, stroke: ink(), 'stroke-width': 1.2 }));
    svg.appendChild(svgEl('text', { x: padL + iw / 2, y: H - 6, 'text-anchor': 'middle', fill: ink(), 'font-size': 11 }, spec.xLabel || 'x'));
    if (yMin < 0 && yMax > 0) {
      svg.appendChild(svgEl('line', { x1: padL, x2: W - padR, y1: sy(0), y2: sy(0), stroke: ink(), 'stroke-dasharray': '4 4', 'stroke-opacity': 0.45 }));
    }
    const pal = palette();
    series.forEach((arr, idx) => {
      let d = '', pen = false;
      arr.forEach((v, i) => {
        if (!Number.isFinite(v)) { pen = false; return; }
        d += `${pen ? 'L' : 'M'}${sx(xs[i]).toFixed(1)},${sy(v).toFixed(1)} `;
        pen = true;
      });
      if (d) svg.appendChild(svgEl('path', { d, fill: 'none', stroke: pal[idx % pal.length], 'stroke-width': idx === 0 ? 2.2 : 1.7 }));
    });
    const out = fig.querySelector('.gv-readout');
    if (out) {
      const mid = Math.floor(series[0].length / 2);
      const valStr = series.map((a, i) => `${spec.seriesLabels[i]}=${fmt(a[mid])}`).join(' · ');
      out.textContent = `${spec.paramLabel}=${fmt(param)} | Mitte x=${fmt(xs[mid])}: ${valStr}`;
    }
  }

  function initPlots() {
    document.querySelectorAll('[data-gv7-plot]').forEach((fig) => {
      const spec = JSON.parse(fig.getAttribute('data-gv7-plot'));
      const sl = fig.querySelector('input[data-p1]');
      const valSpan = fig.querySelector('.val');
      const legend = fig.querySelector('.gv5-legend');
      if (legend) {
        legend.innerHTML = '';
        const pal = palette();
        spec.seriesLabels.forEach((lab, i) => {
          const sp = document.createElement('span');
          const sw = document.createElement('i');
          sw.className = 'gv5-swatch';
          sw.style.background = pal[i % pal.length];
          sp.appendChild(sw);
          sp.appendChild(document.createTextNode(lab));
          legend.appendChild(sp);
        });
      }
      const update = () => {
        const p = sl ? Number(sl.value) : (spec.val || 1);
        if (valSpan) valSpan.textContent = fmt(p);
        renderPlot(fig, spec, p);
      };
      if (sl) sl.addEventListener('input', update);
      update();
    });
  }

  function initProofPlayers() {
    document.querySelectorAll('[data-gv-player]').forEach((box) => {
      const steps = Array.from(box.querySelectorAll('.gv-step'));
      if (!steps.length) return;
      let idx = 0;
      const counter = box.querySelector('[data-step-counter]');
      const prevBtn = box.querySelector('[data-step-prev]');
      const nextBtn = box.querySelector('[data-step-next]');
      const show = (k) => {
        idx = Math.max(0, Math.min(steps.length - 1, k));
        steps.forEach((el, i) => el.classList.toggle('is-active', i === idx));
        if (counter) counter.textContent = `Schritt ${idx + 1} / ${steps.length}`;
        if (prevBtn) prevBtn.disabled = idx === 0;
        if (nextBtn) nextBtn.disabled = idx === steps.length - 1;
      };
      if (prevBtn) prevBtn.addEventListener('click', () => show(idx - 1));
      if (nextBtn) nextBtn.addEventListener('click', () => show(idx + 1));
      steps.forEach((el, i) => el.addEventListener('click', () => show(i)));
      show(0);
    });
  }

  document.addEventListener('DOMContentLoaded', () => {
    initPlots();
    initProofPlayers();
    new MutationObserver(() => initPlots()).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme', 'class'] });
  });
})();
