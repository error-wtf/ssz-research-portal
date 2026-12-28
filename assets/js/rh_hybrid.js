/* Interactive explorers & clickable transitive DAG for rh-proof-candidate.html
 * (Formal Hybrid Proof: HybridB4.hybrid_riemannHypothesis : RiemannHypothesis).
 * Zero inline scripts; strictly CSP-safe. Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const el = (id) => document.getElementById(id);
  const esc = (s) =>
    String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  function modPow(base, exp, mod) {
    let r = 1n, b = BigInt(base) % BigInt(mod), e = BigInt(exp), m = BigInt(mod);
    while (e > 0n) {
      if (e & 1n) r = (r * b) % m;
      b = (b * b) % m;
      e >>= 1n;
    }
    return Number(r);
  }

  function isPrime(n) {
    if (n < 2) return false;
    if (n % 2 === 0) return n === 2;
    for (let i = 3; i * i <= n; i += 2) {
      if (n % i === 0) return false;
    }
    return true;
  }

  function legendreSym(a, p) {
    const x = ((a % p) + p) % p;
    if (x === 0) return 0;
    const r = modPow(x, (p - 1) / 2, p);
    return r === 1 ? 1 : -1;
  }

  function findPrimesMod18480(count) {
    const res = [];
    for (let k = 0; res.length < count; k++) {
      const d = 18480 * k + 9239;
      if (isPrime(d)) res.push(d);
    }
    return res;
  }

  function initMod18480Lab() {
    const sel = el("hyb-d-select");
    const tbody = el("hyb-channel-tbody");
    const summary = el("hyb-d-summary");
    if (!sel || !tbody || !summary) return;

    const ds = findPrimesMod18480(6);
    sel.innerHTML = ds.map((d) => `<option value="${d}">d = ${d.toLocaleString("en-US")}</option>`).join("");

    const render = () => {
      const d = Number(sel.value);
      const q = (d + 1) / 4;
      const smallCheck = [2, 3, 5, 7, 11].map((p) => ({
        p,
        div: q % p === 0,
        leg: legendreSym(p, d),
      }));
      summary.innerHTML =
        `<code>d = ${d.toLocaleString("en-US")}</code> · <code>d mod 18480 = ${d % 18480}</code> · ` +
        `<code>d mod 8 = ${d % 8}</code> · <code>(d+1)/4 = ${q.toLocaleString("en-US")}</code> · ` +
        smallCheck
          .map((s) => `<code>(${s.p}/d)=${s.leg >= 0 ? "+" : ""}${s.leg}${s.div ? " ✓" : " ✗"}</code>`)
          .join(" ");

      const rows = [];
      for (let m = 0; m < 10 && rows.length < 8; m++) {
        const n = 18480 * m + 1;
        if (m === 0) {
          rows.push({ n, type: "1 (unit)", leg: 1, lam: 0, w: 0 });
          continue;
        }
        const leg = legendreSym(n, d);
        let lam = 0, type = "composite";
        if (isPrime(n)) {
          lam = Math.log(n);
          type = "prime";
        } else {
          // Check prime powers
          let tmp = n;
          for (let p = 2; p * p <= tmp; p++) {
            if (tmp % p === 0) {
              let e = 0;
              while (tmp % p === 0) { tmp /= p; e++; }
              if (tmp === 1) { lam = Math.log(p); type = `${p}^${e}`; }
              break;
            }
          }
        }
        rows.push({ n, type, leg, lam, w: lam * (1 - leg) });
      }
      tbody.innerHTML = rows
        .map(
          (r) =>
            `<tr><td class="v56-num">${r.n.toLocaleString("en-US")}</td>` +
            `<td><code>${esc(r.type)}</code></td>` +
            `<td class="v56-num">${r.leg >= 0 ? "+" : ""}${r.leg}</td>` +
            `<td class="v56-num">${r.lam.toFixed(4)}</td>` +
            `<td class="v56-num"><strong>${r.w.toFixed(4)}</strong></td></tr>`
        )
        .join("");
    };
    sel.addEventListener("change", render);
    render();
  }

  function initScaleLab() {
    const epsIn = el("hyb-eps-slider");
    const epsVal = el("hyb-eps-val");
    const out = el("hyb-scale-out");
    const svg = el("hyb-scale-svg");
    if (!epsIn || !epsVal || !out || !svg) return;

    const render = () => {
      const eps = Number(epsIn.value);
      const eta = Math.min(eps / 16, 1 / 200);
      const expBound = 8 * eta - 0.5;
      const betaPrime = 8 * eta + 0.5;
      epsVal.textContent = eps.toFixed(3);
      out.innerHTML =
        `<code>η = min(ε/16, 1/200) = ${eta.toFixed(6)}</code> · ` +
        `<code>η/6 = ${(eta / 6).toFixed(6)} &gt; 0</code> · ` +
        `<code>8η − ½ = ${expBound.toFixed(6)} ≤ −½ + ε (${(-0.5 + eps).toFixed(3)})</code> · ` +
        `<code>β′ = 8η + ½ = ${betaPrime.toFixed(6)}</code> (forces <code>L(s,χ) ≠ 0</code> for <code>Re(s) &gt; ${betaPrime.toFixed(4)}</code>).`;

      // Scale ladder SVG: log(log b) << log x << log x1 << log b
      const bars = [
        { label: "log(log b) = η·log x", val: 0.14, note: "x^η", color: "#38bdf8" },
        { label: "log x (target scale)", val: 0.36, note: "t = 10⁶ log x", color: "#3b82f6" },
        { label: "log x₁ ≥ 10⁶ log x", val: 0.65, note: "in [t, t²]", color: "#f59e0b" },
        { label: "log b = x^η ≥ 10⁶ log x₁", val: 0.94, note: "g ∈ [b²⁰, b²²]", color: "#10b981" },
      ];
      const W = 580, H = 148, PL = 185, PR = 110, rowH = 29;
      let inner = `<line x1="${PL}" y1="14" x2="${PL}" y2="${14 + bars.length * rowH + 6}" stroke="currentColor" stroke-opacity="0.35"/>`;
      bars.forEach((b, i) => {
        const y = 20 + i * rowH;
        const bw = b.val * (W - PL - PR);
        inner +=
          `<text x="${PL - 8}" y="${y + 13}" font-size="10.5" text-anchor="end" fill="currentColor" opacity="0.88">${b.label}</text>` +
          `<rect x="${PL}" y="${y}" width="${bw.toFixed(1)}" height="17" rx="4" fill="${b.color}" fill-opacity="0.85"/>` +
          `<text x="${(PL + bw + 8).toFixed(1)}" y="${y + 12.5}" font-size="10.5" font-weight="600" fill="${b.color}">${b.note}</text>`;
      });
      inner += `<text x="${(PL + W - PR) / 2}" y="${H - 6}" font-size="10" text-anchor="middle" fill="currentColor" opacity="0.72">Schematic ordinal hierarchy in grh-compact New.Data.AdmissibleData (not drawn to linear scale)</text>`;
      svg.innerHTML = inner;
    };
    epsIn.addEventListener("input", render);
    render();
  }

  function initHybridDag() {
    const svg = el("hyb-dag-svg");
    const detail = el("hyb-dag-detail");
    if (!svg || !detail) return;

    const nodes = [
      { id: "params", x: 18, y: 20, w: 148, h: 48, label: "Parameters", sub: "18480 | N₀, d≡9239", kind: "ext",
        src: "grh-compact/src/New/Data/Different.lean",
        desc: "Defines N₀ with 18480 | N₀, prime d with N₀ | 2(d+1) and ¬N₀ | (d+1). Forces d ≡ 7 mod 8 and χ_K(p) = +1 for every p | N₁." },
      { id: "abc", x: 18, y: 88, w: 148, h: 48, label: "Thms A, B, C", sub: "short / enough / long", kind: "ext",
        src: "grh-compact/src/New/Endgame/{ShortAndEnough,LongForms}.lean",
        desc: "Short forms (A), enough forms (B), and integral forms are long (C) across indefinite U(r) rows and definite U(k) columns with m theta lifts." },
      { id: "star", x: 196, y: 54, w: 150, h: 48, label: "star_inequality (⋆)", sub: "m·rem ≤ (log b)²·𝓑", kind: "ext",
        src: "grh-compact/src/New/Main.lean:121",
        desc: "Combines A, B, C, heightPerRow_le, and HeightLe.nonneg (product formula). Main term h_main = m·k·𝖴 cancels between upper and lower bounds." },
      { id: "evpe", x: 376, y: 54, w: 162, h: 48, label: "eventually_primeError", sub: "≤ x^(8η − 1/2)", kind: "ext",
        src: "grh-compact/src/New/Main.lean:149",
        desc: "Pairs star_inequality with IsPolar.exists_window_sub_mul_le (log x₁ ∈ [t, t²], t = 10⁶ log x) to isolate R_{N₀}(x) ≤ x^(8η − 1/2)." },
      { id: "adapt", x: 196, y: 126, w: 150, h: 48, label: "parameters18480", sub: "primeError = R_{d,Q}", kind: "casu",
        src: "beweise@4db0b5a: HybridAdapter18480.lean:30–108",
        desc: "Casu–Casu specialization Q = 18480, d ≡ 9239 [MOD 18480]; proves exact equality primeError d 18480 x = R_dQ d 18480 x and sets η = min(ε/16, 1/200)." },
      { id: "landau", x: 376, y: 126, w: 162, h: 48, label: "entireL_ne_zero", sub: "IsPolar.landau", kind: "ext",
        src: "grh-compact/src/New/Endgame/OneSidedCriterion.lean:28",
        desc: "Applies Landau's lemma (PolarLandau.lean) plus zero-free quadratic twist (exists_entireL_quadTwist_ne_zero) to unit class a = 9239 mod 18480." },
      { id: "zeta", x: 568, y: 54, w: 148, h: 48, label: "ζ(s) ≠ 0 (Re > ½)", sub: "changeLevel 1→18480", kind: "casu",
        src: "HybridAdapter18480.lean:112–179",
        desc: "Transfers entireL (1 : DirichletCharacter ℂ 18480) s ≠ 0 to riemannZeta s ≠ 0 for Re(s) > 1/2, s ≠ 1." },
      { id: "rh", x: 568, y: 126, w: 148, h: 48, label: "hybrid_RH", sub: "RiemannHypothesis", kind: "casu",
        src: "HybridAdapter18480.lean:184–215",
        desc: "Applies completedRiemannZeta_one_sub and Gammaℝ_eq_zero_iff to conclude Mathlib's RiemannHypothesis. Axioms: [propext, Classical.choice, Quot.sound]." },
      { id: "excl", x: 18, y: 154, w: 148, h: 44, label: "EXCLUDED", sub: "New.grh / Challenge", kind: "excl",
        src: "Verified in hybrid_lean.txt (forbiddenHits=[])",
        desc: "Not imported or referenced anywhere in the transitive dependency closure of HybridB4.hybrid_riemannHypothesis (visited=207,729 constants, BAD=0)." },
    ];
    const edges = [
      ["params", "star"], ["abc", "star"], ["star", "evpe"],
      ["params", "adapt"], ["evpe", "adapt"], ["evpe", "landau"],
      ["adapt", "landau"], ["landau", "zeta"], ["zeta", "rh"],
    ];
    const byId = Object.fromEntries(nodes.map((n) => [n.id, n]));
    const colorMap = { casu: "#3b82f6", ext: "#f59e0b", excl: "#64748b" };

    let html = `<defs><marker id="hybArr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0,1 L9,5 L0,9 z" fill="currentColor" opacity="0.55"/></marker></defs>`;
    edges.forEach(([a, b]) => {
      const na = byId[a], nb = byId[b];
      const x1 = na.x + na.w, y1 = na.y + na.h / 2;
      const x2 = nb.x, y2 = nb.y + nb.h / 2;
      if (x1 <= x2) {
        const mx = (x1 + x2) / 2;
        html += `<path d="M${x1},${y1} C${mx},${y1} ${mx},${y2} ${x2},${y2}" fill="none" stroke="currentColor" stroke-opacity="0.42" stroke-width="1.5" marker-end="url(#hybArr)"/>`;
      } else {
        const sx = na.x + na.w / 2, sy = na.y + na.h, tx = nb.x + nb.w / 2, ty = nb.y;
        const my = (sy + ty) / 2;
        html += `<path d="M${sx},${sy} C${sx},${my} ${tx},${my} ${tx},${ty}" fill="none" stroke="currentColor" stroke-opacity="0.42" stroke-width="1.5" marker-end="url(#hybArr)"/>`;
      }
    });
    nodes.forEach((n) => {
      const c = colorMap[n.kind];
      const dash = n.kind === "excl" ? ' stroke-dasharray="4 3"' : "";
      html +=
        `<g class="rh-dag-node" data-nid="${n.id}" tabindex="0" role="button" aria-label="${esc(n.label)}">` +
        `<rect x="${n.x}" y="${n.y}" width="${n.w}" height="${n.h}" rx="8" fill="${c}" fill-opacity="0.12" stroke="${c}" stroke-width="1.5"${dash}/>` +
        `<text x="${n.x + n.w / 2}" y="${n.y + 19}" font-size="11" font-weight="700" text-anchor="middle" fill="currentColor">${esc(n.label)}</text>` +
        `<text x="${n.x + n.w / 2}" y="${n.y + 35}" font-size="9.2" text-anchor="middle" fill="currentColor" opacity="0.78">${esc(n.sub)}</text>` +
        `</g>`;
    });
    svg.innerHTML = html;

    const show = (id) => {
      const n = byId[id];
      if (!n) return;
      svg.querySelectorAll(".rh-dag-node").forEach((g) => g.classList.toggle("selected", g.dataset.nid === id));
      const tag = n.kind === "casu" ? "Casu–Casu Adapter" : n.kind === "ext" ? "External grh-compact@72fead1" : "Explicitly Excluded";
      detail.innerHTML =
        `<strong>${esc(n.label)}</strong> · <span class="v56-pill ${n.kind === "casu" ? "info" : n.kind === "ext" ? "warn" : ""}">${esc(tag)}</span><br>` +
        `<code>${esc(n.src)}</code> — ${esc(n.desc)}`;
    };
    svg.querySelectorAll(".rh-dag-node").forEach((g) => {
      g.addEventListener("click", () => show(g.dataset.nid));
      g.addEventListener("keydown", (e) => {
        if (e.key === "Enter" || e.key === " ") { e.preventDefault(); show(g.dataset.nid); }
      });
    });
    show("rh");
  }

  function init() {
    initMod18480Lab();
    initScaleLab();
    initHybridDag();
  }
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
