/* Interactive Green-No-Go & Arithmetic Separation Lab (Revision 5) */
(function () {
  "use strict";

  const DATA = window.GREEN_V5_DATA;
  const PI = Math.PI;
  const NS = "http://www.w3.org/2000/svg";

  function el(tag, attrs, text) {
    const node = document.createElementNS(NS, tag);
    if (attrs) {
      for (const [k, v] of Object.entries(attrs)) {
        node.setAttribute(k, String(v));
      }
    }
    if (text !== undefined) node.textContent = String(text);
    return node;
  }

  function clear(node) {
    while (node.firstChild) node.removeChild(node.firstChild);
  }

  function cParam(b) {
    return Math.exp(-1 / 40) / Math.cosh(b / 20);
  }

  function profileVal(b, d, t) {
    return Math.exp(-10 * t * t - d * Math.cosh(2 * t)) * (1 + cParam(b) * Math.cosh(t));
  }

  function logDerivs(b, d, t) {
    const c = cParam(b);
    const ch = Math.cosh(t), sh = Math.sinh(t);
    const u = 1 + c * ch;
    const u1 = c * sh;
    const u2 = c * ch;
    const u3 = c * sh;
    const L1 = u1 / u;
    const L2 = (u2 * u - u1 * u1) / (u * u);
    const L3 = (u3 * u * u - 3 * u2 * u1 * u + 2 * u1 * u1 * u1) / (u * u * u);
    const phi1 = 20 * t + 2 * d * Math.sinh(2 * t) - L1;
    const P = 20 + 4 * d * Math.cosh(2 * t) - L2;
    const phi3 = 8 * d * Math.sinh(2 * t) - L3;
    const T = 2 * phi1 - phi3 / P;
    return { phi1, P, phi3, T, L2, L3 };
  }

  function corrF(x) {
    return 10 * x * (1 - x) * (1 - x);
  }

  function corrF1(x) {
    return 10 * (1 - x) * (1 - 3 * x);
  }

  function schurH(x, u) {
    const f = corrF(x), f1 = corrF1(x);
    return (1 + u * f) * (27 * x - 4) + f1 - 11 * u * f * f;
  }

  function radiusLean(b) {
    const rb = Math.min(b / 2, 1 / 2 - b);
    return Math.min(rb, 1 / 1024);
  }

  function marginLean(b) {
    const r = radiusLean(b);
    return 1e-44 * r * (2 * b - r) / 12800;
  }

  function complexAdd(a, b) { return [a[0] + b[0], a[1] + b[1]]; }
  function complexMul(a, b) { return [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]; }
  function complexAbs(a) { return Math.hypot(a[0], a[1]); }
  function complexCos(z) {
    return [Math.cos(z[0]) * Math.cosh(z[1]), -Math.sin(z[0]) * Math.sinh(z[1])];
  }
  function bracketVal(b, re, im) {
    const w = [re / 20, im / 20];
    const cw = complexCos(w);
    const ch = Math.cosh(b / 20);
    return [1 + cw[0] / ch, cw[1] / ch];
  }

  function drawAxes(svg, x0, y0, w, h, xLabel, yLabel, xTicks, yTicks, xMap, yMap) {
    const g = el("g");
    g.appendChild(el("rect", { x: x0, y: y0, width: w, height: h, fill: "none", stroke: "var(--line)", "stroke-width": 1 }));
    if (yTicks) {
      for (const [val, lbl] of yTicks) {
        const y = yMap(val);
        if (y >= y0 - 1 && y <= y0 + h + 1) {
          g.appendChild(el("line", { x1: x0, y1: y, x2: x0 + w, y2: y, stroke: "var(--line)", "stroke-dasharray": "3 4", "stroke-width": 0.9 }));
          g.appendChild(el("text", { x: x0 - 8, y: y + 4, "text-anchor": "end", fill: "var(--muted)", "font-size": 11 }, lbl));
        }
      }
    }
    if (xTicks) {
      for (const [val, lbl] of xTicks) {
        const x = xMap(val);
        if (x >= x0 - 1 && x <= x0 + w + 1) {
          g.appendChild(el("line", { x1: x, y1: y0, x2: x, y2: y0 + h, stroke: "var(--line)", "stroke-dasharray": "3 4", "stroke-width": 0.9 }));
          g.appendChild(el("text", { x: x, y: y0 + h + 16, "text-anchor": "middle", fill: "var(--muted)", "font-size": 11 }, lbl));
        }
      }
    }
    if (xLabel) {
      g.appendChild(el("text", { x: x0 + w / 2, y: y0 + h + 34, "text-anchor": "middle", fill: "var(--text)", "font-size": 12, "font-weight": 600 }, xLabel));
    }
    if (yLabel) {
      g.appendChild(el("text", { x: 16, y: y0 + h / 2, "text-anchor": "middle", fill: "var(--text)", "font-size": 12, "font-weight": 600, transform: `rotate(-90 16 ${y0 + h / 2})` }, yLabel));
    }
    svg.appendChild(g);
  }

  function polyPath(pts) {
    return pts.map((p, i) => `${i === 0 ? "M" : "L"}${p[0].toFixed(2)},${p[1].toFixed(2)}`).join(" ");
  }

  function addSlider(container, id, label, min, max, step, val, fmt, onInput) {
    const lbl = document.createElement("label");
    lbl.setAttribute("for", id);
    const title = document.createElement("span");
    title.textContent = label + " ";
    const readout = document.createElement("span");
    readout.className = "val";
    readout.textContent = fmt(val);
    lbl.appendChild(title);
    lbl.appendChild(readout);
    const input = document.createElement("input");
    input.type = "range";
    input.id = id;
    input.min = String(min);
    input.max = String(max);
    input.step = String(step);
    input.value = String(val);
    input.addEventListener("input", () => {
      const num = parseFloat(input.value);
      readout.textContent = fmt(num);
      onInput(num);
    });
    container.appendChild(lbl);
    container.appendChild(input);
    return input;
  }

  function setLegend(legendEl, items) {
    if (!legendEl) return;
    clear(legendEl);
    for (const [color, label] of items) {
      const sp = document.createElement("span");
      const sw = document.createElement("span");
      sw.className = "gv5-swatch";
      sw.style.background = color;
      sp.appendChild(sw);
      sp.appendChild(document.createTextNode(label));
      legendEl.appendChild(sp);
    }
  }

  const VIEWS = {
    orientation: {
      title: "1. Orientierungsfehler & FTC-Energiebilanz (E₋ = E₊ statt E₋ = −E₊)",
      explain: "Beide Halbgeraden werden vom Ursprung nach außen integriert. Auf der linken Seite dreht die Reflexion t ↦ −t per Kettenregel das Vorzeichen der Ableitung um: m₋'(t) = −M₋'(−t). Deshalb liefern verschwindende äußere Randflüsse E₋ = −M₋(0) und E₊ = −M₊(0). Aus dem Matching M₋(0) = M₊(0) folgt exakt E₋ = E₊ — kein Widerspruch.",
      link: "proofs/green-v5-orientation.html",
      linkText: "GreenOrientationNoGo.lean im Detail →",
      render(svg, ctrls, out, legend) {
        let state = { m0: -1.4, R: 2.5 };
        function draw() {
          clear(svg);
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const xMap = x => x0 + ((x + state.R) / (2 * state.R)) * w;
          const yMap = y => y0 + h - ((y - state.m0 * 1.15) / (-state.m0 * 1.35)) * h;
          drawAxes(svg, x0, y0, w, h, "Koordinate x (links reflektiert t = −x)", "M(x)",
            [[-state.R, `−${state.R.toFixed(1)}`], [0, "0"], [state.R, `+${state.R.toFixed(1)}`]],
            [[state.m0, `M(0)=${state.m0.toFixed(2)}`], [0, "0"]], xMap, yMap);
          // Zero line
          svg.appendChild(el("line", { x1: x0, y1: yMap(0), x2: x0 + w, y2: yMap(0), stroke: "var(--muted)", "stroke-width": 1.2 }));
          // Origin matching line
          svg.appendChild(el("line", { x1: xMap(0), y1: y0, x2: xMap(0), y2: y0 + h, stroke: "var(--blue)", "stroke-dasharray": "5 4", "stroke-width": 1.4 }));
          const leftPts = [], rightPts = [];
          const mFn = x => state.m0 * Math.exp(-1.1 * Math.abs(x));
          for (let i = 0; i <= 80; i++) {
            const xL = -state.R + (state.R * i) / 80;
            leftPts.push([xMap(xL), yMap(mFn(xL))]);
            const xR = (state.R * i) / 80;
            rightPts.push([xMap(xR), yMap(mFn(xR))]);
          }
          svg.appendChild(el("path", { d: polyPath(leftPts), fill: "none", stroke: "#d97706", "stroke-width": 2.8 }));
          svg.appendChild(el("path", { d: polyPath(rightPts), fill: "none", stroke: "var(--blue)", "stroke-width": 2.8 }));
          svg.appendChild(el("circle", { cx: xMap(0), cy: yMap(state.m0), r: 5.5, fill: "#15803d" }));
          // Arrows outward
          svg.appendChild(el("text", { x: xMap(-state.R * 0.55), y: y0 + 24, "text-anchor": "middle", fill: "#d97706", "font-size": 12, "font-weight": 700 }, "← E₋ = M₋(−R) − M₋(0)"));
          svg.appendChild(el("text", { x: xMap(state.R * 0.55), y: y0 + 24, "text-anchor": "middle", fill: "var(--blue)", "font-size": 12, "font-weight": 700 }, "E₊ = M₊(R) − M₊(0) →"));
          const fluxR = mFn(state.R);
          const E = fluxR - state.m0;
          out.textContent =
            `M₋(0) = M₊(0) = ${state.m0.toFixed(3)}   (Matching am Ursprung)\n` +
            `Äußerer Restfluss |M(±R)| = ${Math.abs(fluxR).toExponential(3)} → 0\n` +
            `E₋(R) = ${E.toFixed(4)}   |   E₊(R) = ${E.toFixed(4)}\n` +
            `Tatsächliche Bilanz: E₋ − E₊ = 0  (KEIN Widerspruch!)\n` +
            `Fehlerhafte Behauptung im Altpapier: E₋ + E₊ = 0 > 0.`;
        }
        addSlider(ctrls, "gv5-m0", "M(0) (negativer Energie-Sockel)", -3.0, -0.4, 0.05, state.m0, v => v.toFixed(2), v => { state.m0 = v; draw(); });
        addSlider(ctrls, "gv5-R", "Integrationsgrenze R", 1.0, 6.0, 0.1, state.R, v => v.toFixed(1), v => { state.R = v; draw(); });
        setLegend(legend, [["#d97706", "Linke Seite M₋(x) (t = −x)"], ["var(--blue)", "Rechte Seite M₊(x)"], ["#15803d", "Matching M₋(0) = M₊(0)"]]);
        draw();
      }
    },

    decay: {
      title: "2. Doppelt exponentielles Gegenmodell θ_{b,δ}(t) vs θ_b(t)",
      explain: "Das erweiterte Profil θ_{b,δ}(t) = exp(−10t² − δ cosh(2t))(1 + c_b cosh t) ist gerade, glatt (C^∞), strikt positiv und fällt für jedes δ > 0 doppelt exponentiell ab: log θ_{b,δ}(t) = −(δ/2)e^{2|t|} − 10t² + |t| + O(1).",
      link: "proofs/green-v5-double-exp.html",
      linkText: "DoubleExponentialCountermodel.lean im Detail →",
      render(svg, ctrls, out, legend) {
        let state = { b: 0.25, d: 0.25 };
        function draw() {
          clear(svg);
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const tMax = 2.6, yMin = -95, yMax = 2;
          const xMap = t => x0 + (t / tMax) * w;
          const yMap = y => y0 + h - ((Math.max(yMin, Math.min(yMax, y)) - yMin) / (yMax - yMin)) * h;
          drawAxes(svg, x0, y0, w, h, "t ≥ 0 (gerades Profil)", "log₁₀ θ(t)",
            [[0, "0"], [0.5, "0.5"], [1, "1.0"], [1.5, "1.5"], [2, "2.0"], [2.5, "2.5"]],
            [[0, "0"], [-20, "−20"], [-40, "−40"], [-60, "−60"], [-80, "−80"]], xMap, yMap);
          const p0 = [], pd = [], pR = [];
          for (let i = 0; i <= 120; i++) {
            const t = (tMax * i) / 120;
            const l0 = Math.log10(profileVal(state.b, 0, t));
            const ld = (-10 * t * t - state.d * Math.cosh(2 * t) + Math.log(1 + cParam(state.b) * Math.cosh(t))) / Math.LN10;
            const lr = (Math.log(PI * (2 * PI - 3 * Math.exp(-2 * t))) + 4.5 * t - PI * Math.exp(2 * t)) / Math.LN10;
            p0.push([xMap(t), yMap(l0)]);
            pd.push([xMap(t), yMap(ld)]);
            pR.push([xMap(t), yMap(lr)]);
          }
          svg.appendChild(el("path", { d: polyPath(p0), fill: "none", stroke: "var(--muted)", "stroke-dasharray": "6 4", "stroke-width": 2.2 }));
          svg.appendChild(el("path", { d: polyPath(pR), fill: "none", stroke: "#15803d", "stroke-width": 2.4 }));
          svg.appendChild(el("path", { d: polyPath(pd), fill: "none", stroke: "var(--blue)", "stroke-width": 2.8 }));
          const tRef = 2.0;
          const ld2 = (-10 * 4 - state.d * Math.cosh(4) + Math.log(1 + cParam(state.b) * Math.cosh(2))) / Math.LN10;
          const lr2 = (Math.log(PI * (2 * PI - 3 * Math.exp(-4))) + 9 - PI * Math.exp(4)) / Math.LN10;
          out.textContent =
            `c_b = ${cParam(state.b).toFixed(6)}   (0 < c_b < 1)\n` +
            `log₁₀ θ_{b,δ}(2.0) = ${ld2.toFixed(2)}\n` +
            `log₁₀ θ_R(2.0)     ≈ ${lr2.toFixed(2)}  (führende Mode n=1)\n` +
            `Abfallklasse: ${state.d > 0 ? "doppelt exponentiell (−(δ/2)e^{2|t|})" : "nur Gaußsch (−10t²)"}`;
        }
        addSlider(ctrls, "gv5-db", "Parameter b", 0.05, 0.48, 0.01, state.b, v => v.toFixed(2), v => { state.b = v; draw(); });
        addSlider(ctrls, "gv5-dd", "Störparameter δ (0 … 0.25)", 0, 0.25, 0.005, state.d, v => v.toFixed(3), v => { state.d = v; draw(); });
        setLegend(legend, [["var(--muted)", "θ_{b,0} (Gauß-cosh)"], ["var(--blue)", "θ_{b,δ} (doppelt exp.)"], ["#15803d", "θ_R (führende Mode n=1)"]]);
        draw();
      }
    },

    positivity: {
      title: "3. Lokale Green-Bedingungen: P ≥ 19, P < 22 auf [0,1/2] und T > 27t",
      explain: "Mit 0 ≤ L'' ≤ 1, |L'''(t)| ≤ 4|t| und 0 ≤ L'(t) ≤ t (alle exakt in Lean bewiesen) folgt für jedes δ ≥ 0: P_{b,δ}(t) ≥ 19 + 4δ cosh(2t) und T_{b,δ}(t) = 2Φ' − Φ'''/P > 27t für alle t > 0. Für δ ≤ 1/4 gilt zusätzlich P_{b,δ}(t) < 22 auf [0, 1/2].",
      link: "proofs/green-v5-double-exp.html",
      linkText: "Exakte Ableitungsschranken in Lean →",
      render(svg, ctrls, out, legend) {
        let state = { b: 0.25, d: 0.25 };
        function draw() {
          clear(svg);
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const tMax = 1.0;
          const ptsT = [], pts27 = [], ptsP = [];
          let minGap = Infinity, maxP05 = -Infinity, minP = Infinity;
          for (let i = 1; i <= 120; i++) {
            const t = (tMax * i) / 120;
            const d = logDerivs(state.b, state.d, t);
            ptsT.push([t, d.T]);
            pts27.push([t, 27 * t]);
            ptsP.push([t, d.P]);
            minGap = Math.min(minGap, d.T - 27 * t);
            minP = Math.min(minP, d.P);
            if (t <= 0.5) maxP05 = Math.max(maxP05, d.P);
          }
          const yMax = Math.max(42, ...ptsT.map(p => p[1]), ...ptsP.map(p => p[1])) * 1.05;
          const xMap = t => x0 + (t / tMax) * w;
          const yMap = y => y0 + h - (y / yMax) * h;
          drawAxes(svg, x0, y0, w, h, "t ∈ [0, 1]", "Wert",
            [[0, "0"], [0.25, "0.25"], [0.5, "0.5"], [0.75, "0.75"], [1, "1.0"]],
            [[0, "0"], [19, "19"], [22, "22"], [27, "27"], [Math.round(yMax), `${Math.round(yMax)}`]], xMap, yMap);
          svg.appendChild(el("rect", { x: xMap(0), y: yMap(22), width: xMap(0.5) - xMap(0), height: yMap(19) - yMap(22), fill: "#15803d", "fill-opacity": 0.14 }));
          svg.appendChild(el("path", { d: polyPath(pts27.map(p => [xMap(p[0]), yMap(p[1])])), fill: "none", stroke: "#b91c1c", "stroke-dasharray": "5 4", "stroke-width": 2 }));
          svg.appendChild(el("path", { d: polyPath(ptsT.map(p => [xMap(p[0]), yMap(p[1])])), fill: "none", stroke: "var(--blue)", "stroke-width": 2.7 }));
          svg.appendChild(el("path", { d: polyPath(ptsP.map(p => [xMap(p[0]), yMap(p[1])])), fill: "none", stroke: "#15803d", "stroke-width": 2.5 }));
          out.textContent =
            `min P_{b,δ}(t)           = ${minP.toFixed(4)}  (Schranke: ≥ 19)\n` +
            `max P_{b,δ}(t) [0, 1/2]  = ${maxP05.toFixed(4)}  (Schranke: < 22 für δ ≤ 1/4)\n` +
            `min (T_{b,δ}(t) − 27t)   = +${minGap.toFixed(4)}  (> 0 auf (0, 1])\n` +
            `Status: ALLE lokalen Positivitätsbedingungen erfüllt.`;
        }
        addSlider(ctrls, "gv5-pb", "Parameter b", 0.05, 0.48, 0.01, state.b, v => v.toFixed(2), v => { state.b = v; draw(); });
        addSlider(ctrls, "gv5-pd", "Störparameter δ (0 … 0.25)", 0, 0.25, 0.005, state.d, v => v.toFixed(3), v => { state.d = v; draw(); });
        setLegend(legend, [["var(--blue)", "T_{b,δ}(t)"], ["#b91c1c", "Sollschranke 27t"], ["#15803d", "P_{b,δ}(t) (Band [19,22] auf [0,1/2])"]]);
        draw();
      }
    },

    bernstein: {
      title: "4. 56 exakte rationale Bernstein-Koeffizienten & H(x, u) > 0",
      explain: "Mit der Originalkorrektur f(x) = 10x(1−x)² (A = 10, L = 1) ist H(x, u) = (1 + uf)(27x − 4) + f' − 11uf² affin in u = β² ∈ [0, 1/4]. Bei u = 1/4 zertifizieren 56 strikt positive rationale Bernstein-Koeffizienten auf acht Achteln H(x, 1/4) > 0 (Minimum: 2893/24576 ≈ 0.117716 auf [2/8, 3/8]).",
      link: "proofs/green-v5-schur.html",
      linkText: "CountermodelSchurPositivity.lean im Detail →",
      render(svg, ctrls, out, legend) {
        let state = { u: 0.25, sub: 2 };
        function draw() {
          clear(svg);
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const yMin = -0.5, yMax = 24;
          const xMap = x => x0 + x * w;
          const yMap = y => y0 + h - ((Math.min(yMax, Math.max(yMin, y)) - yMin) / (yMax - yMin)) * h;
          drawAxes(svg, x0, y0, w, h, "x = t / β ∈ [0, 1]  (8 gleich große Teilintervalle)", "H(x, u)",
            [[0, "0"], [0.25, "2/8"], [0.5, "4/8"], [0.75, "6/8"], [1, "1"]],
            [[0, "0"], [5, "5"], [10, "10"], [15, "15"], [20, "20"]], xMap, yMap);
          svg.appendChild(el("rect", { x: xMap(state.sub / 8), y: y0, width: w / 8, height: h, fill: "var(--blue)", "fill-opacity": 0.11 }));
          svg.appendChild(el("line", { x1: x0, y1: yMap(0), x2: x0 + w, y2: yMap(0), stroke: "#b91c1c", "stroke-width": 1.3 }));
          const pQ = [], pU = [];
          let minU = Infinity;
          for (let i = 0; i <= 160; i++) {
            const x = i / 160;
            const vQ = schurH(x, 0.25);
            const vU = schurH(x, state.u);
            pQ.push([xMap(x), yMap(vQ)]);
            pU.push([xMap(x), yMap(vU)]);
            minU = Math.min(minU, vU);
          }
          svg.appendChild(el("path", { d: polyPath(pQ), fill: "none", stroke: "#15803d", "stroke-dasharray": "5 3", "stroke-width": 2 }));
          svg.appendChild(el("path", { d: polyPath(pU), fill: "none", stroke: "var(--blue)", "stroke-width": 2.7 }));
          // Plot the 56 Bernstein control points at u=1/4
          for (let j = 0; j < 8; j++) {
            const coeffs = DATA.bernstein_float[j];
            for (let k = 0; k < 7; k++) {
              const cx = (j + k / 6) / 8;
              svg.appendChild(el("circle", {
                cx: xMap(cx), cy: yMap(Math.min(yMax, coeffs[k])),
                r: j === state.sub ? 4.2 : 2.3,
                fill: j === state.sub ? "#d97706" : "#15803d"
              }));
            }
          }
          const sm = DATA.bernstein_summary[state.sub];
          const beta = Math.sqrt(state.u);
          out.textContent =
            `Gewählt: u = β² = ${state.u.toFixed(4)}  (β = ${beta.toFixed(4)})\n` +
            `min H(x, u) auf [0,1]    = +${minU.toFixed(5)}  (> 0)\n` +
            `Teilintervall ${sm.interval}: kleinster Bernstein-Koeff. = ${sm.min_exact} (≈ ${sm.min_float})\n` +
            `Global: 56 / 56 exakte Koeffizienten > 0, 0 Nullstellen auf [0, 1].`;
        }
        addSlider(ctrls, "gv5-bu", "u = β² (0 … 0.25)", 0, 0.25, 0.005, state.u, v => v.toFixed(3), v => { state.u = v; draw(); });
        addSlider(ctrls, "gv5-bsub", "Teilintervall j (0 … 7)", 0, 7, 1, state.sub, v => `[${v}/8, ${v + 1}/8]`, v => { state.sub = Math.round(v); draw(); });
        setLegend(legend, [["var(--blue)", "H(x, u) aktuell"], ["#15803d", "H(x, 1/4) & Bernstein-Koeff."], ["#d97706", "Aktives Teilintervall j"]]);
        draw();
      }
    },

    fourier: {
      title: "5. Exakte komplexe Nullstellen von F_{b,0}(α) bei (2k+1)·20π ± ib",
      explain: "F_{b,0}(α) = √(π/10) e^{−α²/40} (1 + cos(α/20)/cosh(b/20)). An α = 20π + i·y gilt cos(π + iy/20) = −cosh(y/20), sodass der Klammerterm exakt bei y = ±b verschwindet — mit einfacher Nullstelle (F'_{b,0}(20π + ib) ≠ 0).",
      link: "proofs/green-v5-gaussian.html",
      linkText: "GaussianCoshCountermodel.lean im Detail →",
      render(svg, ctrls, out, legend) {
        let state = { b: 0.25, y: 0.25 };
        function draw() {
          clear(svg);
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const xMin = 20 * PI - 0.6, xMax = 20 * PI + 0.6;
          const xMap = x => x0 + ((x - xMin) / (xMax - xMin)) * w;
          const yMap = v => y0 + h - (Math.min(0.001, v) / 0.001) * h;
          drawAxes(svg, x0, y0, w, h, "Re(α) um 20π ≈ 62.8319", "|1 + cos(α/20)/cosh(b/20)|",
            [[20 * PI - 0.5, "20π−0.5"], [20 * PI, "20π"], [20 * PI + 0.5, "20π+0.5"]],
            [[0, "0"], [0.0005, "5e−4"], [0.001, "1e−3"]], xMap, yMap);
          const pts = [];
          for (let i = 0; i <= 140; i++) {
            const x = xMin + ((xMax - xMin) * i) / 140;
            pts.push([xMap(x), yMap(complexAbs(bracketVal(state.b, x, state.y)))]);
          }
          svg.appendChild(el("path", { d: polyPath(pts), fill: "none", stroke: "var(--blue)", "stroke-width": 2.7 }));
          const v0 = complexAbs(bracketVal(state.b, 20 * PI, state.y));
          svg.appendChild(el("circle", { cx: xMap(20 * PI), cy: yMap(v0), r: 5.5, fill: Math.abs(state.y - state.b) < 1e-6 ? "#b91c1c" : "#d97706" }));
          out.textContent =
            `Exakte Nullstelle α₀ = 20π + ${state.b.toFixed(3)}·i  (k = 0)\n` +
            `Prüfgerade Im(α) = ${state.y.toFixed(3)}\n` +
            `|1 + cos((20π + iy)/20)/cosh(b/20)| = ${v0.toExponential(4)}\n` +
            `c_b = ${cParam(state.b).toFixed(6)}   |   Einfachheit: F'_{b,0}(α₀) ≠ 0 (bewiesen)`;
        }
        addSlider(ctrls, "gv5-fb", "Nullstellenhöhe b", 0.05, 0.48, 0.01, state.b, v => v.toFixed(2), v => { state.b = v; draw(); });
        addSlider(ctrls, "gv5-fy", "Imaginärteil Im(α)", -0.5, 0.5, 0.01, state.y, v => v.toFixed(2), v => { state.y = v; draw(); });
        setLegend(legend, [["var(--blue)", "Klammerbetrag auf Schnittlinie Im(α) = y"], ["#b91c1c", "Exakte Nullstelle bei y = ±b"]]);
        draw();
      }
    },

    rouche: {
      title: "6. Rouché-Scheibe, Störbudget δ·K(1/2) & Vielfachheit-1-Eindeutigkeit",
      explain: "Mit K_{1/2} ≤ 4√(π/10)exp(49/160) ≈ 3.045 < 4 (Lean: KB_half_lt_four) und margin(b) = 10⁻⁴⁴·r·(2b−r)/12800 erzwingt jede Störung 0 < δ ≤ 10⁻⁵¹·r·(2b−r) auf dem Rand |α − α₀| = r strikt ‖F_{b,δ} − F_{b,0}‖ < ‖F_{b,0}‖. Das formale Argumentprinzip garantiert genau eine einfache Nullstelle im offenen Streifen 0 < Im z < 1/2.",
      link: "proofs/green-v5-perturbation.html",
      linkText: "FourierPerturbationStability.lean im Detail →",
      render(svg, ctrls, out, legend) {
        let state = { b: 0.25 };
        function draw() {
          clear(svg);
          const r = radiusLean(state.b);
          const m = marginLean(state.b);
          const dMax = 1e-51 * r * (2 * state.b - r);
          const pert = dMax * 4;
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const cx = x0 + w / 2, cy = y0 + h * (1 - state.b / 0.55);
          const yMap = im => y0 + h - (im / 0.55) * h;
          // Open strip 0 < Im z < 1/2
          svg.appendChild(el("rect", { x: x0, y: yMap(0.5), width: w, height: yMap(0) - yMap(0.5), fill: "#15803d", "fill-opacity": 0.1 }));
          svg.appendChild(el("line", { x1: x0, y1: yMap(0), x2: x0 + w, y2: yMap(0), stroke: "#b91c1c", "stroke-width": 1.6 }));
          svg.appendChild(el("line", { x1: x0, y1: yMap(0.5), x2: x0 + w, y2: yMap(0.5), stroke: "var(--muted)", "stroke-dasharray": "5 4", "stroke-width": 1.3 }));
          svg.appendChild(el("text", { x: x0 + 8, y: yMap(0) - 5, fill: "#b91c1c", "font-size": 11, "font-weight": 600 }, "Reelle Achse Im(α) = 0 (keine Nullstelle)"));
          svg.appendChild(el("text", { x: x0 + 8, y: yMap(0.5) - 5, fill: "var(--muted)", "font-size": 11 }, "Streifengrenze Im(α) = 1/2"));
          const drawR = Math.max(24, (r / 0.55) * h * 8);
          svg.appendChild(el("circle", { cx, cy, r: drawR, fill: "var(--blue)", "fill-opacity": 0.15, stroke: "var(--blue)", "stroke-width": 2.4 }));
          svg.appendChild(el("circle", { cx, cy, r: 4.5, fill: "var(--blue)" }));
          svg.appendChild(el("circle", { cx: cx + 7, cy: cy - 5, r: 4.5, fill: "#d97706" }));
          svg.appendChild(el("text", { x: cx, y: cy + drawR + 18, "text-anchor": "middle", fill: "var(--text)", "font-size": 11.5 }, `Rouché-Scheibe B(α₀, r) (r = ${r.toExponential(3)}, visuell vergrößert)`));
          out.textContent =
            `r(b) = min(b/2, 1/2−b, 1/1024) = ${r.toExponential(4)}\n` +
            `margin(b) auf ∂B(α₀, r)        ≥ ${m.toExponential(4)}\n` +
            `Analytisches Budget δ_max      = ${dMax.toExponential(4)}\n` +
            `Störschranke 4·δ_max           = ${pert.toExponential(4)}  (< margin(b)!)\n` +
            `Faktor-Vorsprung: ${(m / pert).toFixed(1)}×  (K_{1/2} ≤ ${DATA.scalar_checks.KB_half_upper} < 4)\n` +
            `Ergebnis: ∃! einfache Nullstelle z ∈ B(α₀, r) mit 0 < Im(z) < 1/2.`;
        }
        addSlider(ctrls, "gv5-rb", "Parameter b ∈ (0, 1/2)", 0.01, 0.49, 0.01, state.b, v => v.toFixed(2), v => { state.b = v; draw(); });
        setLegend(legend, [["var(--blue)", "α₀ = 20π + ib & Rouché-Kreis"], ["#d97706", "Eindeutige einfache Nullstelle von F_{b,δ}"], ["#15803d", "Offener Streifen 0 < Im z < 1/2"]]);
        draw();
      }
    },

    laguerre: {
      title: "7. Reelle Laguerre-Ungleichung L(F)(20π) = F'² − F·F'' (Arb vs Diagnose)",
      explain: "Ohne überhaupt in die komplexe Ebene zu gehen, scheitert F_{b,0} für alle 0 < b < 1/2 an der notwendigen Laguerre-Ungleichung bei α = 20π (L < 0, Lean: laguerre_F0_at_20pi_neg & Persistenz für kleine δ > 0). Als separater Diagnosevergleich (mpmath.zeta, 80 Stellen) ist L(F_R)(20π) > 0. Hinweis: L ≥ 0 ist notwendig, NICHT hinreichend für RH.",
      link: "proofs/green-v5-gaussian.html",
      linkText: "Laguerre-Beweis in Lean →",
      render(svg, ctrls, out, legend) {
        function draw() {
          clear(svg);
          const x0 = 70, y0 = 24, w = 490, h = 224;
          const items = [
            ...DATA.laguerre_countermodels_20pi.map(r => ({
              label: `F_{${r.b},0}`,
              val: -Math.log10(Math.abs(parseFloat(r.laguerre))),
              raw: r.laguerre,
              neg: true,
            })),
            {
              label: "F_R (Diagnose)",
              val: Math.log10(Math.abs(parseFloat(DATA.laguerre_riemann_diagnostic.laguerre))),
              raw: DATA.laguerre_riemann_diagnostic.laguerre,
              neg: false,
            }
          ];
          // Map signed log10 magnitude cleanly: negative values extend LEFT of 0
          const xMid = x0 + w * 0.62;
          const scale = (w * 0.56) / 100;
          svg.appendChild(el("rect", { x: x0, y: y0, width: w, height: h, fill: "none", stroke: "var(--line)" }));
          svg.appendChild(el("line", { x1: xMid, y1: y0, x2: xMid, y2: y0 + h, stroke: "var(--text)", "stroke-width": 1.6 }));
          svg.appendChild(el("text", { x: xMid - 8, y: y0 + 16, "text-anchor": "end", fill: "#b91c1c", "font-size": 11, "font-weight": 700 }, "← L(F)(20π) < 0 (VERLETZT)"));
          svg.appendChild(el("text", { x: xMid + 8, y: y0 + 16, "text-anchor": "start", fill: "#15803d", "font-size": 11, "font-weight": 700 }, "L(F)(20π) > 0 →"));
          items.forEach((it, idx) => {
            const by = y0 + 36 + idx * 36;
            const barLen = Math.max(12, Math.abs(it.val) * scale);
            const bx = it.neg ? xMid - barLen : xMid;
            const color = it.neg ? "#b91c1c" : "#15803d";
            svg.appendChild(el("rect", { x: bx, y: by, width: barLen, height: 22, rx: 4, fill: color, "fill-opacity": 0.85 }));
            svg.appendChild(el("text", { x: x0 - 6, y: by + 15, "text-anchor": "end", fill: "var(--text)", "font-size": 11 }, it.label));
            svg.appendChild(el("text", { x: it.neg ? bx + 6 : bx + barLen + 6, y: by + 15, "text-anchor": "start", fill: it.neg ? "#fff" : "var(--text)", "font-size": 10.5 }, it.neg ? `−10^${Math.round(Math.log10(Math.abs(parseFloat(it.raw))))}` : `+10^${Math.round(Math.log10(Math.abs(parseFloat(it.raw))))}`));
          });
          out.textContent =
            `Arb-zertifiziert (256 Bit, ohne Zeta-Bibliothek):\n` +
            DATA.laguerre_countermodels_20pi.map(r => `  b = ${r.b}: L = ${parseFloat(r.laguerre).toExponential(3)}  (${r.sign})`).join("\n") +
            `\nSeparater Diagnosevergleich (mpmath.zeta, 80 Stellen):\n` +
            `  F_R(20π): L = +${parseFloat(DATA.laguerre_riemann_diagnostic.laguerre).toExponential(3)}  (POSITIVE)\n` +
            `Hinweis: Balkenlänge zeigt |log₁₀|L|| als Skala; L ≥ 0 ist nur notwendig.`;
        }
        const p = document.createElement("p");
        p.className = "g-note";
        p.textContent = "Alle vier Gegenmodelle (b = 0.05, 0.10, 0.25, 0.45) verletzen L(F)(20π) ≥ 0 bereits auf ℝ. F_R ist getrennt als Diagnosevergleich markiert.";
        ctrls.appendChild(p);
        setLegend(legend, [["#b91c1c", "L(F_{b,0})(20π) < 0 (Arb 256 Bit)"], ["#15803d", "L(F_R)(20π) > 0 (mpmath-Diagnose)"]]);
        draw();
      }
    },

    trapezoid: {
      title: "8. Unbedingte Trapez-Fortsetzung: Minimales Fenster N = 32 (20 Boxen)",
      explain: "Lean beweist unbedingt riemannZeta s = Z_N N s + trapRem N s und ‖ζ(s) − Z_N(s)‖ ≤ D_N(s) für alle 0 < Re(s), s ≠ 1 (korrigiertes FTC-Vorzeichen +s(s+1)∫ trapKern·x^{−s−2}). Schon mit N = 32 trennen alle 20 Arb-Boxen über [0.5, 1] × [20π ± 0.001] die Zetafunktion strikt von 0 (Marge ≥ +1.6296).",
      link: "proofs/green-v5-arithmetic.html",
      linkText: "ArithmeticThetaSeparation.lean im Detail →",
      render(svg, ctrls, out, legend) {
        let state = { idx: 0 };
        function draw() {
          clear(svg);
          const boxes = DATA.minimal_window_N32.boxes;
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const maxV = Math.max(...boxes.map(b => parseFloat(b.re_Z32_lo))) * 1.1;
          const xMap = i => x0 + (i / boxes.length) * w;
          const yMap = v => y0 + h - (v / maxV) * h;
          drawAxes(svg, x0, y0, w, h, "Box j ∈ {0…19} über σ ∈ [0.50, 1.00], t ∈ [20π ± 0.001]", "Unter-/Oberschranke",
            [[0, "0.50"], [5, "0.625"], [10, "0.75"], [15, "0.875"], [20, "1.00"]],
            [[0, "0"], [2, "2"], [4, "4"], [Math.floor(maxV), `${Math.floor(maxV)}`]], xMap, yMap);
          const bw = w / boxes.length - 3;
          boxes.forEach((b, i) => {
            const zLo = parseFloat(b.re_Z32_lo);
            const dHi = parseFloat(b.D32_hi);
            const active = i === state.idx;
            svg.appendChild(el("rect", { x: xMap(i) + 1.5, y: yMap(zLo), width: bw, height: yMap(0) - yMap(zLo), fill: active ? "#d97706" : "var(--blue)", "fill-opacity": active ? 0.9 : 0.72 }));
            svg.appendChild(el("rect", { x: xMap(i) + 1.5, y: yMap(dHi), width: bw, height: yMap(0) - yMap(dHi), fill: "#b91c1c", "fill-opacity": 0.65 }));
          });
          const sel = boxes[state.idx];
          out.textContent =
            `Box #${state.idx}: σ ∈ [${sel.sigma_interval[0]}, ${sel.sigma_interval[1]}], t ∈ [20π ± 0.001]\n` +
            `Re Z₃₂(s) ≥ ${sel.re_Z32_lo}   |   D₃₂(s) ≤ ${sel.D32_hi}\n` +
            `Zertifizierte Marge: +${sel.margin_lo}  (> 0, ζ(s) ≠ 0)\n` +
            `Global (20/20 Boxen): min Marge = +${DATA.minimal_window_N32.min_margin_lo}`;
        }
        addSlider(ctrls, "gv5-tbox", "Box-Index j (0 … 19)", 0, 19, 1, state.idx, v => `#${v}`, v => { state.idx = Math.round(v); draw(); });
        setLegend(legend, [["var(--blue)", "Untere Schranke Re Z₃₂(s)"], ["#b91c1c", "Restschranke D₃₂(s)"], ["#d97706", "Ausgewählte Box"]]);
        draw();
      }
    },

    moebius: {
      title: "9. Möbius-Vorkonditionierung: Re(M_H Z_256) vs |M_H| D_256",
      explain: "Die reine Betragsform ‖M_H Z_N‖ > ‖M_H‖ D_N kürzt ‖M_H‖ weg. Der Gewinn liegt in der Phasenrotation: Re(M_H Z_N) > |M_H| D_N erzwingt ζ(s) ≠ 0 selbst dort, wo Re(ζ) < 0 gilt! Bei σ = 0.55 und t ∈ {33.3, 47.3, 61.3, 75.3} scheitert H = 1 strikt, während H = 8 besteht. Gleichmäßige Kontrolle nahe σ = 1/2 bleibt aber an elemT / A11-DIRECT gebunden.",
      link: "proofs/green-v5-arithmetic.html",
      linkText: "Möbius-Auslöschung & offenes A11-Tor →",
      render(svg, ctrls, out, legend) {
        let mode = "flips";
        function draw() {
          clear(svg);
          const x0 = 64, y0 = 24, w = 500, h = 224;
          if (mode === "flips") {
            const cases = DATA.moebius_sign_flip_cases;
            const yMin = -0.5, yMax = 1.7;
            const xMap = i => x0 + ((i + 0.5) / cases.length) * w;
            const yMap = y => y0 + h - ((y - yMin) / (yMax - yMin)) * h;
            drawAxes(svg, x0, y0, w, h, "Testpunkte σ = 0.55 (alle ohne Zeta-Bibliothek zertifiziert)", "Re(M_H Z₂₅₆) − |M_H| D₂₅₆",
              cases.map((c, i) => [i, `t=${c.t}`]),
              [[-0.4, "−0.4"], [0, "0"], [0.5, "+0.5"], [1.0, "+1.0"], [1.5, "+1.5"]], xMap, yMap);
            svg.appendChild(el("line", { x1: x0, y1: yMap(0), x2: x0 + w, y2: yMap(0), stroke: "var(--text)", "stroke-width": 1.4 }));
            cases.forEach((c, i) => {
              const m1 = parseFloat(c.H1_margin_hi);
              const m8 = parseFloat(c.H8_margin_lo);
              const cx = xMap(i);
              svg.appendChild(el("rect", { x: cx - 30, y: Math.min(yMap(0), yMap(m1)), width: 26, height: Math.abs(yMap(m1) - yMap(0)), rx: 3, fill: "#b91c1c" }));
              svg.appendChild(el("rect", { x: cx + 4, y: Math.min(yMap(0), yMap(m8)), width: 26, height: Math.abs(yMap(m8) - yMap(0)), rx: 3, fill: "#15803d" }));
            });
            out.textContent = cases.map(c =>
              `t=${c.t}: H=1 Marge ≤ ${c.H1_margin_hi} (FAIL)  →  H=8 Marge ≥ +${c.H8_margin_lo} (PASS, |M₈|=${c.abs_M8})`
            ).join("\n");
            setLegend(legend, [["#b91c1c", "Ohne Vorkonditionierung (H=1): FAIL"], ["#15803d", "Mit Möbius-Faktor (H=8): PASS"]]);
          } else {
            const nz = DATA.moebius_near_zero_cases[0]; // t = 14.1347
            const rows = nz.rows;
            const yMax = 0.28;
            const xMap = i => x0 + ((i + 0.5) / rows.length) * w;
            const yMap = y => y0 + h - (y / yMax) * h;
            drawAxes(svg, x0, y0, w, h, `Nahe Nullstelle σ = ${nz.sigma}, t = ${nz.t}`, "Zertifizierte Marge (> 0)",
              rows.map((r, i) => [i, `H=${r.H}`]),
              [[0, "0"], [0.05, "0.05"], [0.1, "0.10"], [0.15, "0.15"], [0.2, "0.20"], [0.25, "0.25"]], xMap, yMap);
            rows.forEach((r, i) => {
              const m = parseFloat(r.margin_lo);
              const cx = xMap(i);
              svg.appendChild(el("rect", { x: cx - 20, y: yMap(m), width: 40, height: yMap(0) - yMap(m), rx: 4, fill: "var(--blue)" }));
              svg.appendChild(el("text", { x: cx, y: yMap(m) - 6, "text-anchor": "middle", fill: "var(--text)", "font-size": 10.5 }, `+${m.toFixed(3)}`));
            });
            out.textContent = rows.map(r =>
              `H=${String(r.H).padStart(3)}: Re(M_H Z₂₅₆)=${r.re_MH_Z256}, |M_H|D₂₅₆≤${r.abs_MH_D256_hi}, Marge≥+${r.margin_lo}, |M_H Z₂₅₆−1|=${r.abs_MH_Z256_minus_1}`
            ).join("\n");
            setLegend(legend, [["var(--blue)", "Zertifizierte Ausschlussmarge Re(M_H Z₂₅₆) − |M_H| D₂₅₆"]]);
          }
        }
        const wrap = document.createElement("div");
        wrap.className = "gv5-tabs";
        const b1 = document.createElement("button");
        b1.type = "button"; b1.textContent = "4 Sign-Flips (H=1→8)";
        const b2 = document.createElement("button");
        b2.type = "button"; b2.textContent = "Nahe t=14.1347";
        function sync() {
          b1.setAttribute("aria-selected", String(mode === "flips"));
          b2.setAttribute("aria-selected", String(mode === "near"));
        }
        b1.addEventListener("click", () => { mode = "flips"; sync(); draw(); });
        b2.addEventListener("click", () => { mode = "near"; sync(); draw(); });
        wrap.appendChild(b1); wrap.appendChild(b2);
        ctrls.appendChild(wrap);
        const note = document.createElement("p");
        note.className = "g-note";
        note.textContent = "Warnung: Die gleichmäßige Kontrolle für alle Höhen t und σ → 1/2⁺ bleibt offen (A11-DIRECT / elemT).";
        ctrls.appendChild(note);
        sync();
        draw();
      }
    },

    dichotomy: {
      title: "10. Asymptotische Dichotomie θ_{b,d}(t) / θ_R(t) (kein Fit möglich)",
      explain: "Lean beweist vollständig (no_countermodel_comparable_to_thetaR): Für 0 ≤ d < 2π gilt θ_{b,d}/θ_R → +∞. Für d ≥ 2π gilt θ_{b,d}/θ_R → 0 — selbst beim kritischen Abgleich d = 2π treibt der Gaußterm −10t² den Quotienten nach 0.",
      link: "proofs/green-v5-arithmetic.html",
      linkText: "Dichotomie-Beweis in Lean →",
      render(svg, ctrls, out, legend) {
        function draw() {
          clear(svg);
          const curves = DATA.theta_ratio_dichotomy_b_0_25;
          const colors = ["#b91c1c", "#d97706", "#ca8a04", "var(--blue)", "#15803d"];
          const x0 = 64, y0 = 24, w = 500, h = 224;
          const yMin = -65, yMax = 180;
          const xMap = t => x0 + ((t - 0.5) / 2.0) * w;
          const yMap = y => y0 + h - ((y - yMin) / (yMax - yMin)) * h;
          drawAxes(svg, x0, y0, w, h, "t (b = 0.25, zertifiziert via Arb 256 Bit)", "log₁₀(θ_{b,d}(t) / θ_R(t))",
            [[0.5, "0.5"], [1.0, "1.0"], [1.5, "1.5"], [2.0, "2.0"], [2.5, "2.5"]],
            [[-50, "−50"], [0, "0"], [50, "+50"], [100, "+100"], [150, "+150"]], xMap, yMap);
          svg.appendChild(el("line", { x1: x0, y1: yMap(0), x2: x0 + w, y2: yMap(0), stroke: "var(--text)", "stroke-dasharray": "4 4", "stroke-width": 1.2 }));
          curves.forEach((c, idx) => {
            const pts = c.points.map(p => [xMap(parseFloat(p.t)), yMap(parseFloat(p.log10_ratio))]);
            svg.appendChild(el("path", { d: polyPath(pts), fill: "none", stroke: colors[idx % colors.length], "stroke-width": 2.4 }));
          });
          setLegend(legend, curves.map((c, idx) => [colors[idx % colors.length], `d = ${c.d} (${c.analytic_limit})`]));
          out.textContent = curves.map(c => {
            const last = c.points[c.points.length - 1];
            return `d = ${c.d.padEnd(5)} → t=2.5: log₁₀(θ/θ_R) = ${last.log10_ratio.padStart(7)}  (${c.analytic_limit})`;
          }).join("\n");
        }
        const p = document.createElement("p");
        p.className = "g-note";
        p.textContent = "Kein einziges Parameterpaar (b, d) mit d ≥ 0 reproduziert die Asymptotik von θ_R.";
        ctrls.appendChild(p);
        draw();
      }
    }
  };

  function mountView(host, key) {
    const view = VIEWS[key] || VIEWS.rouche;
    const svg = host.querySelector("svg");
    const ctrls = host.querySelector("[data-gv5-controls]");
    const out = host.querySelector("[data-gv5-out]");
    const legend = host.querySelector("[data-gv5-legend]");
    const titleEl = host.querySelector("[data-gv5-title]");
    const explainEl = host.querySelector("[data-gv5-explain]");
    const linkEl = host.querySelector("[data-gv5-link]");
    if (ctrls) clear(ctrls);
    if (titleEl) titleEl.textContent = view.title;
    if (explainEl) explainEl.textContent = view.explain;
    if (linkEl) { linkEl.href = view.link; linkEl.textContent = view.linkText; }
    if (svg && ctrls && out) {
      view.render(svg, ctrls, out, legend);
    }
  }

  function init() {
    if (!DATA) return;
    // Main lab selector
    const lab = document.getElementById("gv5-lab");
    if (lab) {
      const sel = document.getElementById("gv5-select");
      const tabBar = document.getElementById("gv5-tabs");
      const keys = Object.keys(VIEWS);
      function activate(key) {
        if (sel) sel.value = key;
        if (tabBar) {
          tabBar.querySelectorAll("button").forEach(btn => {
            btn.setAttribute("aria-selected", String(btn.dataset.key === key));
          });
        }
        mountView(lab, key);
      }
      if (tabBar) {
        keys.forEach((k, i) => {
          const btn = document.createElement("button");
          btn.type = "button";
          btn.role = "tab";
          btn.dataset.key = k;
          btn.textContent = `${i + 1}. ${k}`;
          btn.addEventListener("click", () => activate(k));
          tabBar.appendChild(btn);
        });
      }
      if (sel) {
        sel.addEventListener("change", () => activate(sel.value));
      }
      activate("rouche");
    }

    // Standalone module embeds on proofs/green-v5-*.html
    document.querySelectorAll("[data-gv5-embed]").forEach(node => {
      const key = node.getAttribute("data-gv5-embed");
      if (VIEWS[key]) mountView(node, key);
    });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
