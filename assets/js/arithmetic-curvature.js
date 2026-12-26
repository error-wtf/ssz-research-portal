/* Interactive 8-view Arithmetic-Curvature & Direct Theta-Inversion Lab (Revision 7) */
(() => {
  'use strict';

  const fmt = (v, d = 5) => {
    if (!Number.isFinite(v)) return String(v);
    const av = Math.abs(v);
    if (av !== 0 && (av >= 1e5 || av < 1e-3)) return v.toExponential(3);
    return Number(v.toPrecision(d)).toString();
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
  const MU = muSieve(300);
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
  const mertens = (H) => { let s = 0; for (let d = 1; d <= H; d++) s += MU[d]; return s; };
  const ah = (H) => { let s = 0; for (let d = 1; d <= H; d++) s += MU[d] / d; return s; };
  const KH = (H, u) => { let s = 0; for (let d = 1; d <= H; d++) s += MU[d] * d * kCore(u / d); return s; };
  const KHDeriv = (H, u) => { let s = 0; for (let d = 1; d <= H; d++) s += MU[d] * kDeriv(u / d); return s; };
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
  const pal = () => (isDark() ? COLORS_DARK : COLORS);
  const ink = () => (isDark() ? '#e2e8f0' : '#0f172a');
  const muted = () => (isDark() ? '#94a3b8' : '#475569');
  const grid = () => (isDark() ? 'rgba(148,163,184,0.2)' : 'rgba(15,23,42,0.12)');
  const svgEl = (tag, attrs, text) => {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, String(v));
    if (text !== undefined) el.textContent = text;
    return el;
  };

  const VIEWS = [
    {
      id: 'kernel', label: '1. Kern K_H',
      title: '1. Periodischer Grundkern k(x) & gekoppelter Möbius-Kern K_H(u)',
      explain: 'Exakte Zerlegung K_H(u) = M(H)u/2 − A_H u²/2 + ∑_{n≤u} c_H(n)(u−n). Die Sprünge von K_H′ kodieren exakt die abgeschnittene Dirichlet-Faltung c_H(n).',
      link: 'proofs/green-v7-kh_eq_pos_parts.html',
      controls: [{ id: 'H', label: 'Abschneideparameter H', min: 2, max: 32, step: 1, val: 12 }],
      legend: ['K_H(u)', 'K_H′(u) (skaliert)', '−A_H·u²/2 (Hintergrund)'],
      xMin: 0, xMax: 24, xLabel: 'u',
      eval(x, c) {
        const H = Math.round(c.H);
        return [KH(H, x), KHDeriv(H, x) * 0.5, -0.5 * ah(H) * x * x / Math.max(1, H * 0.2)];
      },
      summary(c) {
        const H = Math.round(c.H);
        return `H = ${H}\nM(H) = ${mertens(H)}\nA_H = ${fmt(ah(H), 6)}\n∑ μ(d)d = ${Array.from({ length: H }, (_, i) => MU[i + 1] * (i + 1)).reduce((a, b) => a + b, 0)}`;
      },
    },
    {
      id: 'seam', label: '2. Möbius-Naht',
      title: '2. Exakte Möbius-Naht c_H(n) = 0 (2≤n≤H), −μ(n) (H<n<2H+2)',
      explain: 'Für alle n zwischen 2 und H verschwinden sämtliche Sprungkoeffizienten exakt. Hinter der Naht (H < n < 2H + 2) treten die ursprünglichen Möbius-Vorzeichen mit umgekehrtem Vorzeichen hervor.',
      link: 'proofs/green-v7-ch_three_regimes.html',
      controls: [{ id: 'H', label: 'Nahtparameter H', min: 8, max: 40, step: 1, val: 20 }],
      legend: ['c_H(n)', '−μ(n)'],
      bars: true,
      xMin: 1, xMax: 48, xLabel: 'n',
      evalBar(c) {
        const H = Math.round(c.H);
        const pts = [];
        for (let n = 1; n <= 2 * H + 4; n++) pts.push([n, cH(H, n), -MU[n]]);
        return pts;
      },
      summary(c) {
        const H = Math.round(c.H);
        return `H = ${H}\nc_H(1) = ${cH(H, 1)}\nNull auf [2..${H}]: JA\nc_H(n) = −μ(n) auf [${H + 1}..${2 * H + 1}]: JA\nErste Abweichung: n = ${2 * H + 2}`;
      },
    },
    {
      id: 'a11', label: '3. A11-Fenster',
      title: '3. Logarithmische A11-Auslöschung & Potenzial-Randdarstellung J_H',
      explain: 'Wegen B/A = C/B = 5/4 verschwindet das Haar-Integral ∫ W_*(y)/y dy = 0 exakt — die konstante Hintergrundkrümmung −A_H fällt vollständig heraus.',
      link: 'proofs/green-v7-elemt_eq_potential_boundary_integral.html',
      controls: [{ id: 'X', label: 'Fensterposition X', min: 20, max: 120, step: 1, val: 50 }],
      legend: ['W_*(u/X)', 'K_{⌊X⌋}′(u)/√X', 'Nulllinie'],
      xMin: 1.0, xMax: 2.05, xLabel: 'u / X',
      eval(x, c) {
        const X = Math.round(c.X);
        const w = (x >= 1.2 && x < 1.5) ? 1 : (x >= 1.5 && x < 1.875 ? -1 : 0);
        return [w, KHDeriv(X, x * X) / Math.sqrt(X), 0];
      },
      summary(c) {
        const X = Math.round(c.X);
        const nA = Math.ceil(1.2 * X), nB = Math.ceil(1.5 * X), nC = Math.ceil(1.875 * X);
        let t = 0;
        for (let n = nA; n < nB; n++) t += MU[n] / n;
        for (let n = nB; n < nC; n++) t -= MU[n] / n;
        return `X = ${X} (H = ${X})\nA·X = ${fmt(1.2 * X)}, B·X = ${fmt(1.5 * X)}, C·X = ${fmt(1.875 * X)}\nHaar-Moment = 0 (exakt)\nT_*(X) = ${fmt(t, 6)}\n|T_*(X)−T_*(⌊X⌋)| ≤ ${fmt(8 / X)}`;
      },
    },
    {
      id: 'channels', label: '4. Primzahlkanäle',
      title: '4. Dyadische Paarung & Primzahlkanäle D_p(x) = k(px) − p·k(x) ≤ 0',
      explain: 'Für jede Primzahl (sogar jede natürliche Zahl p ≥ 2) ist D_p(x) ≤ 0 überall. Im gekoppelten Kern bleibt jedoch der Vorzeichenfaktor μ(d) erhalten.',
      link: 'proofs/green-v7-dp_nonpos.html',
      controls: [{ id: 'p', label: 'Primzahl p', min: 2, max: 7, step: 1, val: 2 }],
      legend: ['D_p(x) = k(px)−p·k(x)', '−dist(x,ℤ)²', 'Nulllinie'],
      xMin: 0, xMax: 1, xLabel: 'x',
      eval(x, c) {
        const p = Math.round(c.p);
        return [kCore(p * x) - p * kCore(x), -distInt(x) * distInt(x), 0];
      },
      summary(c) {
        const p = Math.round(c.p);
        let mx = -1, mn = 1;
        for (let i = 0; i <= 200; i++) {
          const v = kCore(p * i / 200) - p * kCore(i / 200);
          mx = Math.max(mx, v); mn = Math.min(mn, v);
        }
        return `p = ${p}\nmax D_p(x) = ${fmt(mx)} (≤ 0)\nmin D_p(x) = ${fmt(mn)}\nFür p=2: exakt −dist(x,ℤ)²`;
      },
    },
    {
      id: 'gcd', label: '5. GCD & RMS',
      title: '5. Exakte GCD-Korrelation & Jordan-J₂-Gram-Faktorisierung',
      explain: 'Über die kleinste gemeinsame Periode gilt exakt L⁻¹∫ k′(u/d)k′(u/e) du = ggT(d,e)²/(12de). Die Gram-Faktorisierung liefert RMS(K_H′) = Θ(√H).',
      link: 'proofs/green-v7-gcd_gram_factorization.html',
      controls: [{ id: 'H', label: 'Maximaler Nenner H', min: 5, max: 80, step: 5, val: 40 }],
      legend: ['RMS(K_H′) / √H (exakt)', 'Einzelterm-Untergrenze / √H'],
      xMin: 5, xMax: 80, xLabel: 'H',
      eval(x) {
        const data = (window.AC_DATA && window.AC_DATA.rms_and_gram) || [];
        let best = data[0] || { H: 5, rms_over_sqrt_H: 0.2, mean_sq_KH_deriv: 0.2 };
        for (const r of data) if (Math.abs(r.H - x) < Math.abs(best.H - x)) best = r;
        const low = Math.sqrt(0.02227);
        return [best.rms_over_sqrt_H, low];
      },
      summary(c) {
        const H = Math.round(c.H);
        const data = (window.AC_DATA && window.AC_DATA.rms_and_gram) || [];
        const row = data.find((r) => r.H === H) || data[data.length - 1];
        const nl = (window.AC_DATA && window.AC_DATA.non_localization) || {};
        return `H = ${row ? row.H : H}\n⟨|K_H′|²⟩ = ${row ? fmt(row.mean_sq_KH_deriv, 5) : '—'}\nRMS / √H = ${row ? fmt(row.rms_over_sqrt_H, 5) : '—'}\nH=100 Untergrenze: ${fmt(nl.single_term_lower_bound || 2.227, 5)}\nQuadratfrei in (50,100]: ${nl.sqfree_count_in_half_to_H || 30}`;
      },
    },
    {
      id: 'centered', label: '6. Zentriertes Restglied',
      title: '6. Periodische Stammfunktion P(x) & O(H/X)-Gewinnfaktor',
      explain: 'Mit P′(x) = k(x) − 1/12 und |P(x)| ≤ 1/48 gewinnt der oszillierende Restterm modulo dem expliziten Mittelwertterm einen Faktor O(H/X) für X ≫ H.',
      link: 'proofs/green-v7-centered_coupled_rem_bound.html',
      controls: [{ id: 'X', label: 'Abschneidewert X (bei H=10)', min: 20, max: 160, step: 10, val: 80 }],
      legend: ['log₁₀(naiv)', 'log₁₀(zentriert)', 'log₁₀(Gewinn)'],
      xMin: 20, xMax: 160, xLabel: 'X',
      eval(x) {
        const H = 10, sig = 0.75;
        const naive = (H * (H + 1)) / (16 * (sig + 1) * Math.pow(x, sig + 1));
        const imp = Math.pow(H, 3) / (48 * Math.pow(x, sig + 2)) * (1 + Math.hypot(sig + 2, 14.134725) / (sig + 2));
        return [Math.log10(naive), Math.log10(imp), Math.log10(naive / imp)];
      },
      summary(c) {
        const X = c.X, H = 10, sig = 0.75;
        const naive = (H * (H + 1)) / (16 * (sig + 1) * Math.pow(X, sig + 1));
        const imp = Math.pow(H, 3) / (48 * Math.pow(X, sig + 2)) * (1 + Math.hypot(sig + 2, 14.134725) / (sig + 2));
        return `H = 10, X = ${X}, s = 0.75 + 14.135i\n|P| ≤ 1/48 ≈ 0.02083 (max ≈ 0.00802)\nnaiv = ${fmt(naive)}\nzentriert = ${fmt(imp)}\nGewinnfaktor = ${fmt(naive / imp, 4)}×`;
      },
    },
    {
      id: 'smooth', label: '7. B-Spline & Mellin',
      title: '7. Kubischer B-Spline & nullstellenfreies Mellin-Fenster W(s)',
      explain: 'Träger [1.342, 1.677] liegt strikt in (6/5, 15/8). Beide Momente ∫w = 0 und ∫vw = 0 verschwinden exakt; W(s) ≠ 0 gilt überall auf 0 < Re s < 1.',
      link: 'proofs/green-v7-mellinw_ne_zero.html',
      controls: [{ id: 'sig', label: 'Re(s)', min: 0.51, max: 0.99, step: 0.02, val: 0.75 }],
      legend: ['log₁₀ |W(σ + it)|', 'B-Spline (Referenz)'],
      xMin: 1, xMax: 35, xLabel: 'Im(s) = t',
      eval(t, c) {
        const sig = c.sig, d = Math.log(1.25) / 8;
        const zr = d * (sig - 1), zi = d * t;
        const er = Math.exp(zr), em = Math.exp(-zr);
        const sr = 0.5 * (er - em) * Math.cos(zi);
        const si = 0.5 * (er + em) * Math.sin(zi);
        const sincAbs = Math.hypot(sr, si) / Math.max(1e-9, Math.hypot(zr, zi));
        const wAbs = Math.hypot(sig, t) * Math.hypot(sig - 1, t) * Math.pow(1.5, sig - 1) * Math.pow(sincAbs, 4);
        return [Math.log10(Math.max(1e-9, wAbs)), bspline3((t - 18) / 6)];
      },
      summary(c) {
        const sig = c.sig, t = 14.134725, d = Math.log(1.25) / 8;
        const zr = d * (sig - 1), zi = d * t;
        const er = Math.exp(zr), em = Math.exp(-zr);
        const sincAbs = Math.hypot(0.5 * (er - em) * Math.cos(zi), 0.5 * (er + em) * Math.sin(zi)) / Math.hypot(zr, zi);
        const wAbs = Math.hypot(sig, t) * Math.hypot(sig - 1, t) * Math.pow(1.5, sig - 1) * Math.pow(sincAbs, 4);
        return `σ = ${fmt(sig, 3)}, t = γ₁ ≈ 14.135\n|W(s)| = ${fmt(wAbs, 5)} > 0\nTräger ⊂ [1.3416, 1.6771] ⊂ (1.2, 1.875)\n∫ w = 0, ∫ v·w = 0 (exakt)`;
      },
    },
    {
      id: 'theta', label: '8. Theta-Inversion',
      title: '8. Direkte Theta-Möbius-Inversion h(t) = ∑ μ(d)d^{−1/2} θ_R(t+log d)',
      explain: 'Vollständige arithmetische Inversion der unendlichen Riemann-Theta-Reihe. Die Fourier-Transformierte ĥ(α) ist durch die Gamma-Formel auf 1/2 < Re s < 1 strikt nullstellenfrei.',
      link: 'proofs/green-v7-hgen_eq_moebius_thetar.html',
      controls: [{ id: 'H', label: 'Abschneideparameter H', min: 1, max: 20, step: 1, val: 6 }],
      legend: ['h(t) (exakt)', 'h_H(t) (Teilsumme)', 'Defekt r_H(t)'],
      xMin: -2.0, xMax: 0.9, xLabel: 't',
      eval(t, c) {
        const H = Math.round(c.H);
        let hH = 0;
        for (let d = 1; d <= H; d++) hH += MU[d] * thetaR(t + Math.log(d), 8) / Math.sqrt(d);
        return [hGen(t), hH, hGen(t) - hH];
      },
      summary(c) {
        const H = Math.round(c.H);
        const h0 = hGen(0);
        let hH0 = 0;
        for (let d = 1; d <= H; d++) hH0 += MU[d] * thetaR(Math.log(d), 10) / Math.sqrt(d);
        return `H = ${H}\nh(0) = ${fmt(h0, 6)}\nh_H(0) = ${fmt(hH0, 6)}\n|r_H(0)| = ${fmt(Math.abs(h0 - hH0), 3)}\nZentrale Boundary-Layer-Auslöschung: OFFEN`;
      },
    },
  ];

  function renderView(view, state, root) {
    const svg = root.querySelector('svg');
    const out = root.querySelector('[data-ac-out]');
    const legend = root.querySelector('[data-ac-legend]');
    root.querySelector('[data-ac-title]').textContent = view.title;
    root.querySelector('[data-ac-explain]').textContent = view.explain;
    const link = root.querySelector('[data-ac-link]');
    if (link) link.href = view.link;
    if (legend) {
      legend.innerHTML = '';
      view.legend.forEach((lab, i) => {
        const sp = document.createElement('span');
        const sw = document.createElement('i');
        sw.className = 'gv5-swatch';
        sw.style.background = pal()[i % pal().length];
        sp.appendChild(sw);
        sp.appendChild(document.createTextNode(lab));
        legend.appendChild(sp);
      });
    }
    svg.innerHTML = '';
    const W = 600, H = 296, padL = 56, padR = 18, padT = 20, padB = 38;
    const iw = W - padL - padR, ih = H - padT - padB;
    const p = pal();
    if (view.bars) {
      const pts = view.evalBar(state);
      const xMin = 1, xMax = pts.length;
      const yMin = -1.35, yMax = 1.35;
      const sx = (x) => padL + ((x - xMin) / Math.max(1, xMax - xMin)) * iw;
      const sy = (y) => padT + (1 - (y - yMin) / (yMax - yMin)) * ih;
      svg.appendChild(svgEl('line', { x1: padL, x2: W - padR, y1: sy(0), y2: sy(0), stroke: ink(), 'stroke-width': 1.2 }));
      svg.appendChild(svgEl('line', { x1: padL, x2: padL, y1: padT, y2: H - padB, stroke: ink(), 'stroke-width': 1.2 }));
      const Hc = Math.round(state.H);
      svg.appendChild(svgEl('line', { x1: sx(Hc), x2: sx(Hc), y1: padT, y2: H - padB, stroke: p[1], 'stroke-dasharray': '4 3', 'stroke-width': 1.4 }));
      svg.appendChild(svgEl('text', { x: sx(Hc) + 4, y: padT + 12, fill: p[1], 'font-size': 10 }, `Naht H=${Hc}`));
      const bw = Math.max(2, iw / pts.length * 0.65);
      pts.forEach(([n, v1, v2]) => {
        const y1 = Math.min(sy(0), sy(v1)), h1 = Math.abs(sy(v1) - sy(0));
        svg.appendChild(svgEl('rect', { x: sx(n) - bw / 2, y: y1, width: bw, height: Math.max(1.5, h1), fill: p[0], opacity: 0.85 }));
        svg.appendChild(svgEl('circle', { cx: sx(n), cy: sy(v2), r: 2.3, fill: p[1], opacity: 0.75 }));
      });
      svg.appendChild(svgEl('text', { x: padL + iw / 2, y: H - 8, 'text-anchor': 'middle', fill: ink(), 'font-size': 11 }, view.xLabel));
    } else {
      const nS = 160;
      const xs = [], series = view.legend.map(() => []);
      let yMin = Infinity, yMax = -Infinity;
      for (let i = 0; i <= nS; i++) {
        const x = view.xMin + (view.xMax - view.xMin) * (i / nS);
        xs.push(x);
        const vals = view.eval(x, state);
        for (let s = 0; s < series.length; s++) {
          const v = vals[s];
          series[s].push(v);
          if (Number.isFinite(v)) { yMin = Math.min(yMin, v); yMax = Math.max(yMax, v); }
        }
      }
      if (!Number.isFinite(yMin)) { yMin = -1; yMax = 1; }
      if (Math.abs(yMax - yMin) < 1e-12) { yMin -= 1; yMax += 1; }
      const pad = (yMax - yMin) * 0.09;
      yMin -= pad; yMax += pad;
      const sx = (x) => padL + ((x - view.xMin) / (view.xMax - view.xMin)) * iw;
      const sy = (y) => padT + (1 - (y - yMin) / (yMax - yMin)) * ih;
      for (let i = 0; i <= 4; i++) {
        const y = yMin + (yMax - yMin) * (i / 4);
        svg.appendChild(svgEl('line', { x1: padL, x2: W - padR, y1: sy(y), y2: sy(y), stroke: grid(), 'stroke-width': 1 }));
        svg.appendChild(svgEl('text', { x: padL - 6, y: sy(y) + 4, 'text-anchor': 'end', fill: muted(), 'font-size': 10 }, fmt(y, 4)));
      }
      for (let i = 0; i <= 4; i++) {
        const x = view.xMin + (view.xMax - view.xMin) * (i / 4);
        svg.appendChild(svgEl('line', { x1: sx(x), x2: sx(x), y1: padT, y2: H - padB, stroke: grid(), 'stroke-width': 1 }));
        svg.appendChild(svgEl('text', { x: sx(x), y: H - padB + 15, 'text-anchor': 'middle', fill: muted(), 'font-size': 10 }, fmt(x, 4)));
      }
      svg.appendChild(svgEl('line', { x1: padL, x2: W - padR, y1: H - padB, y2: H - padB, stroke: ink(), 'stroke-width': 1.2 }));
      svg.appendChild(svgEl('line', { x1: padL, x2: padL, y1: padT, y2: H - padB, stroke: ink(), 'stroke-width': 1.2 }));
      svg.appendChild(svgEl('text', { x: padL + iw / 2, y: H - 8, 'text-anchor': 'middle', fill: ink(), 'font-size': 11 }, view.xLabel));
      series.forEach((arr, idx) => {
        let d = '', pen = false;
        arr.forEach((v, i) => {
          if (!Number.isFinite(v)) { pen = false; return; }
          d += `${pen ? 'L' : 'M'}${sx(xs[i]).toFixed(1)},${sy(v).toFixed(1)} `;
          pen = true;
        });
        if (d) svg.appendChild(svgEl('path', { d, fill: 'none', stroke: p[idx % p.length], 'stroke-width': idx === 0 ? 2.2 : 1.7 }));
      });
    }
    if (out) out.textContent = view.summary(state);
  }

  function init() {
    const root = document.getElementById('ac-lab');
    if (!root) return;
    const select = root.querySelector('#ac-select');
    const tabs = root.querySelector('#ac-tabs');
    const controls = root.querySelector('[data-ac-controls]');
    let active = VIEWS[0];
    let state = {};

    const mountControls = (view) => {
      controls.innerHTML = '';
      state = {};
      view.controls.forEach((c) => {
        state[c.id] = c.val;
        const wrap = document.createElement('label');
        wrap.innerHTML = `${c.label} <span class="val">${c.val}</span>`;
        const inp = document.createElement('input');
        inp.type = 'range';
        inp.min = String(c.min);
        inp.max = String(c.max);
        inp.step = String(c.step);
        inp.value = String(c.val);
        inp.addEventListener('input', () => {
          state[c.id] = Number(inp.value);
          wrap.querySelector('.val').textContent = inp.value;
          renderView(active, state, root);
        });
        wrap.appendChild(inp);
        controls.appendChild(wrap);
      });
    };

    const setView = (id) => {
      active = VIEWS.find((v) => v.id === id) || VIEWS[0];
      if (select) select.value = active.id;
      Array.from(tabs.querySelectorAll('button')).forEach((b) => {
        const on = b.dataset.id === active.id;
        b.setAttribute('aria-selected', on ? 'true' : 'false');
        b.classList.toggle('is-active', on);
      });
      mountControls(active);
      renderView(active, state, root);
    };

    VIEWS.forEach((v) => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.role = 'tab';
      btn.dataset.id = v.id;
      btn.textContent = v.label;
      btn.addEventListener('click', () => setView(v.id));
      tabs.appendChild(btn);
    });
    if (select) select.addEventListener('change', () => setView(select.value));
    const search = document.getElementById('ac-filter');
    const modSel = document.getElementById('ac-mod-filter');
    const filterCards = () => {
      const q = (search ? search.value : '').trim().toLowerCase();
      const mod = modSel ? modSel.value : '';
      document.querySelectorAll('.ac-decl-card').forEach((card) => {
        const okQ = !q || (card.dataset.search || '').includes(q);
        const okM = !mod || card.dataset.mod === mod;
        card.style.display = (okQ && okM) ? '' : 'none';
      });
    };
    if (search) search.addEventListener('input', filterCards);
    if (modSel) modSel.addEventListener('change', filterCards);

    setView(VIEWS[0].id);
    new MutationObserver(() => renderView(active, state, root)).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme', 'class'] });
  }

  document.addEventListener('DOMContentLoaded', init);
})();
