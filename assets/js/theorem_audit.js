/* Interactive filterable Semantic Theorem Audit (Classes A-F, all 186 dual-Nanoda theorems).
 * Loads data/theorem-audit/SEMANTIC_THEOREM_AUDIT_186.json live (zero hard-coded counts).
 * Human Research Authors: Carmen Casu & Lino Philipp Casu.
 */
(function () {
  "use strict";
  const el = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  async function initAudit() {
    const tbody = el("ta-tbody");
    const summary = el("ta-summary");
    if (!tbody || !summary) return;
    let d;
    try {
      const r = await fetch("data/theorem-audit/SEMANTIC_THEOREM_AUDIT_186.json", { cache: "no-store" });
      if (!r.ok) throw new Error(`HTTP ${r.status}`);
      d = await r.json();
    } catch (e) {
      summary.textContent = "Failed to load semantic theorem audit: " + e.message;
      return;
    }

    const c = d.class_counts_total;
    summary.innerHTML =
      `<strong>${d.total_theorems}</strong> dual-Nanoda theorems across <strong>${d.total_modules}</strong> Lean 4.35.0-rc4 modules · ` +
      `RH-equivalent external imports: <strong>${d.rh_equivalent_imports_found.length}</strong> · ` +
      `<strong>A</strong>: ${c.A || 0} · <strong>B</strong>: ${c.B || 0} · <strong>C</strong>: ${c.C || 0} · ` +
      `<strong>D</strong>: ${c.D || 0} (numeric/witness — <em>not</em> physical proofs) · ` +
      `<strong>E</strong>: ${c.E || 0} (status invariants) · <strong>F</strong>: ${c.F || 0} (conditional reductions).`;

    const selCls = el("ta-class-filter");
    const selSuite = el("ta-suite-filter");
    const search = el("ta-search");
    const countEl = el("ta-count");

    const render = () => {
      const cf = selCls ? selCls.value : "ALL";
      const sf = selSuite ? selSuite.value : "ALL";
      const q = search ? search.value.trim().toLowerCase() : "";
      const rows = d.theorems.filter((r) => {
        if (cf !== "ALL" && r.class !== cf) return false;
        if (sf !== "ALL" && r.suite !== sf) return false;
        if (q && !(r.theorem + " " + r.module + " " + r.semantic_note).toLowerCase().includes(q)) return false;
        return true;
      });
      if (countEl) countEl.textContent = `Showing ${rows.length} / ${d.total_theorems} theorems`;
      tbody.innerHTML = rows
        .map(
          (r) =>
            `<tr><td><strong>${esc(r.class)}</strong></td><td>${esc(r.suite)}</td><td><code>${esc(r.module)}:${r.line}</code></td><td><code>${esc(r.theorem)}</code></td><td>${esc(r.semantic_note)}</td></tr>`
        )
        .join("");
    };

    if (selCls) selCls.addEventListener("change", render);
    if (selSuite) selSuite.addEventListener("change", render);
    if (search) search.addEventListener("input", render);
    render();
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", initAudit);
  } else {
    initAudit();
  }
})();
