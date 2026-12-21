/* Complete Interactive Proof Atlas — backed by error-wtf/beweise data/proof-atlas/ */
(function () {
  const $ = (id) => document.getElementById(id);
  const state = {
    manifest: null,
    openObligations: [],
    domainCache: {},
    playerCache: {},
    currentDomain: 'rh',
    filtered: [],
    selected: null,
    page: 0,
    pageSize: 40,
    playerIdx: 0,
    playerStep: 0,
    playerTimer: null,
    dpSteps: [],
    dpIdx: 0,
    dpTimer: null,
  };

  const DOMAIN_LABELS = {
    'rh': 'RH & Primzahlen',
    'ssz-v26-v27': 'SSZ V26/V27 Euler–Sagnac',
    'ssz-m1': 'SSZ M1 / T01–T09',
    'ssz-core': 'SSZ Carmen-Core',
    'ssz-versions': 'SSZ Modellversionen',
    'mathverify': 'Mathverify-Korrekturen',
    'other': 'Weitere Module',
  };

  const STATUS_CLASS = {
    'STRENG_NANODA': 'canonical',
    'KERNEL_AUDITED': 'tested',
    'OPEN_GATE': 'open',
    'INDEXED': '',
  };

  const CURATED_PLAYERS = [
    {
      title: 'SSZ.V27.tick_unit_circle',
      domain: 'ssz-v26-v27',
      status: 'KERNEL_AUDITED',
      file: 'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DiscreteSagnacTicks.lean',
      summary: 'Exakte Einheitskreisidentität β² + D² = 1 für alle positiven ganzzahligen Tick-Anzahlen a, b ∈ ℕ>₀.',
      steps: [
        { label: 'Definitionen', math: 'β = (a − b)/(a + b),   D = 2√(ab)/(a + b)', note: 'Unabhängig von der absoluten Tick-Zeiteinheit τ > 0 (vgl. tickBeta_indep_tau, tickD_indep_tau).' },
        { label: 'Quadrieren', math: 'β² + D² = ((a − b)² + 4ab) / (a + b)²', note: 'Da a, b > 0 ist, gilt (√(ab))² = ab und a + b > 0.' },
        { label: 'Binomische Identität', math: '(a − b)² + 4ab = a² − 2ab + b² + 4ab = (a + b)²', note: 'Exakte algebraische Schließung über ℝ (nlinarith).' },
        { label: 'Abschluss', math: 'β² + D² = (a + b)² / (a + b)² = 1', note: 'Reine algebraische Identität; die physikalische Identifikation von D mit gemessener Eigenzeit bleibt separat offen.' },
      ],
    },
    {
      title: 'SSZ.V27.Diophantine.card_diophantine_even',
      domain: 'ssz-v26-v27',
      status: 'KERNEL_AUDITED',
      file: 'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/SagnacDiophantineClosure.lean',
      summary: 'Exakte Anzahl positiver ganzzahliger Lösungen von 2ab = m(a + b) für gerades m = 2ˢ · k (s ≥ 1, k ungerade).',
      steps: [
        { label: 'Faktorisierung in ℤ', math: '2ab = m(a + b)  ⟺  (2a − m)(2b − m) = m²', note: 'diophantine_iff_factorized in ℤ vermeidet abgeschnittene ℕ-Subtraktion.' },
        { label: 'Positivität & Parität', math: 'd = 2a − m > 0,   d ≡ m²/d ≡ 0 (mod 2)', note: 'Beide Faktoren müssen für gerades m gerade sein, sonst sind a, b nicht ganzzahlig.' },
        { label: '2-adische Zählung', math: 'd = 2ᵗ · dₖ   mit   1 ≤ t ≤ 2s − 1,   dₖ ∣ k²', note: 'Genau 2s − 1 gültige Exponenten für den Primfaktor 2.' },
        { label: 'Produktformel', math: 'C(m) = (2v₂(m) − 1) · ∏_{p∣m, p≠2} (2vₚ(m) + 1)', note: 'Ergibt z. B. für m = 12 = 2²·3¹ exakt C(12) = 3·3 = 9 Lösungen.' },
      ],
    },
    {
      title: 'RH.A11.Elem.elemMellinClosed_ne_zero_of_re_ne_zero',
      domain: 'rh',
      status: 'KERNEL_AUDITED',
      file: 'forschung/abdeckung/dossiers/beweisversuche/RH_A11/ElementaryMellinKernel.lean',
      summary: 'Der elementare Zweifenster-Kern W_* = 1_{[6/5, 3/2)} − 1_{[3/2, 15/8)} hat eine Mellin-Transformierte ohne Nullstellen außerhalb der imaginären Achse.',
      steps: [
        { label: 'Geometrische Intervalle', math: 'A = 6/5,  B = 3/2,  C = 15/8,  q = B/A = C/B = 5/4', note: 'Kompakter Träger in (1, 2) und exaktes Haar-Nullmoment ∫ W_*(y)/y dy = 0.' },
        { label: 'Geschlossene Mellin-Formel', math: 'Ŵ_*(s) = −Aˢ · (qˢ − 1)² / s   (s ≠ 0)', note: 'Elementar über den Hauptsatz der Differential- und Integralrechnung (elemMellin_eq_closed).' },
        { label: 'Betragsargument', math: '|qˢ| = q^{Re(s)} ≠ 1   für   Re(s) ≠ 0', note: 'Da q = 5/4 > 1 gilt, ist ln q > 0, also qˢ ≠ 1.' },
        { label: 'Nichtverschwindung', math: 'Re(s) ≠ 0  ⟹  Ŵ_*(s) ≠ 0', note: 'Verdeckt keinen hypothetischen Off-Axis-Pol im Mellin-Streifen. Producer bleibt offen!' },
      ],
    },
    {
      title: 'RH.A11.Zeta.riemannHypothesis_of_elem_product_identity',
      domain: 'rh',
      status: 'KERNEL_AUDITED',
      file: 'forschung/abdeckung/dossiers/beweisversuche/RH_A11/ZetaPoleFactor.lean',
      summary: 'Bedingte Reduktion von Mathlibs RiemannHypothesis auf die holomorphe Produktidentität mit J(s) = s·ζ(1+s).',
      steps: [
        { label: 'Ganze Polfaktorfunktion', math: 'J(s) = s · ζ(1 + s),   J(0) = 1', note: 'zetaJ_differentiable beweist Holomorphie auf ganz ℂ über riemannZeta_residue_one.' },
        { label: 'Kritischer Streifen', math: '0 < Re(ρ) < 1   für jede nichttriviale Nullstelle ρ', note: 'nontrivial_zero_mem_open_strip nutzt die Funktionalgleichung riemannZeta_one_sub.' },
        { label: 'Off-Axis-Widerspruch', math: 's₀ = ρ − 1,  J(s₀) = 0  ⟹  0 = s₀ · Ŵ_*(s₀) ≠ 0', note: 'Kein Laurent-Argument und keine Vielfachheitsannahme nötig (off_axis_contradiction_of_product_identity).' },
        { label: 'Symmetrie & Status', math: 'Re(ρ) ≤ 1/2 ∧ Re(1−ρ) ≤ 1/2  ⟹  Re(ρ) = 1/2', note: 'BEDINGTER SATZ: Der unbedingte arithmetische Producer bleibt weiterhin offen.' },
      ],
    },
    {
      title: 'SSZ.M1.finitePlateauTarget_of_gravity_cap_bound',
      domain: 'ssz-m1',
      status: 'KERNEL_AUDITED',
      file: 'forschung/abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauGravityReduction.lean',
      summary: 'Reduktion beider offenen T09-Bedingungen auf eine einzige reine Gravitationsfeldschranke (CAP-DEFICIT).',
      steps: [
        { label: 'Punktweise L²-Schranke', math: '0 < c ≤ e^{y(x)}  ⟹  J₄ ≤ V_gew / (m*² c²)', note: 'J4_le_weightedV_of_exp_lower.' },
        { label: 'Defizitschranke', math: 'E* − (W₂ + W₄) ≤ C·c  ⟹  4·J₄·(E* − H₄) ≤ C² / m*²', note: 'Liefert die explizite Konstante B = C² / m*².' },
        { label: 'Untere Feldschranke', math: 'E_Q(u) ≤ E* − δ  ⟹  √(δ/C) ≤ e^{y(x)/2}', note: 'uniform_exp_half_lower_of_gravity_cap_bound.' },
        { label: 'Offener Kern', math: 'CAP-DEFICIT: E* − (W₂ + W₄) ≤ C·c', note: 'T01–T08 sind bewiesen; CAP-DEFICIT, obere Schranke und Straffheit (T09) bleiben offen.' },
      ],
    },
  ];

  async function loadJSON(url) {
    const r = await fetch(url);
    if (!r.ok) throw new Error(`HTTP ${r.status}: ${url}`);
    return r.json();
  }

  async function ensureDomain(dom) {
    if (!state.domainCache[dom]) {
      const data = await loadJSON(`data/proof-atlas/domains/${dom}.json`);
      state.domainCache[dom] = data.items || [];
    }
    return state.domainCache[dom];
  }

  function renderDashboard() {
    const m = state.manifest;
    if (!m) return;
    $('pa-commit').textContent = m.shortCommit;
    $('pa-commit-link').href = `${m.sourceRepo}/commit/${m.commit}`;
    $('kpi-nanoda').textContent = m.replayReceipt.nanodaTheorems.toLocaleString('de-DE');
    $('kpi-replay-mods').textContent = `${m.replayReceipt.modules} Module · ${m.replayReceipt.groups} Gruppen`;
    $('kpi-indexed').textContent = m.indexed.declarations.toLocaleString('de-DE');
    $('kpi-files').textContent = `${m.indexed.leanFiles} Lean-Dateien · ${m.indexed.theoremsAndLemmas.toLocaleString('de-DE')} Thm/Lem`;
    $('kpi-edges').textContent = m.indexed.dependencyEdges.toLocaleString('de-DE');
    $('kpi-gates').textContent = `${m.replayReceipt.intentionallyRedGates} rot`;
    $('kpi-bv').textContent =
      (m.beweisversucheAudited.RH_A11.theorems +
       m.beweisversucheAudited.V26_SagnacClosure.theorems +
       m.beweisversucheAudited.T09_Vorarbeiten.theorems).toString();
    $('kpi-bv-sub').textContent =
      `RH_A11 ${m.beweisversucheAudited.RH_A11.theorems} · V26/27 ${m.beweisversucheAudited.V26_SagnacClosure.theorems} · T09 ${m.beweisversucheAudited.T09_Vorarbeiten.theorems}`;

    // Coverage table
    const tbody = $('cov-tbody');
    tbody.innerHTML = '';
    for (const [dom, info] of Object.entries(m.indexed.byDomain)) {
      const pct = info.declarations ? Math.round((info.documented / info.declarations) * 100) : 0;
      const tr = document.createElement('tr');
      tr.innerHTML = `
        <td><strong>${DOMAIN_LABELS[dom] || dom}</strong></td>
        <td>${info.declarations}</td>
        <td>${info.thm_lemma}</td>
        <td>${info.nanoda}</td>
        <td>${info.kernel_audited}</td>
        <td>${info.open_gate}</td>
        <td>${info.documented} (${pct}%)</td>`;
      tbody.appendChild(tr);
    }
  }

  function renderOpenObligations() {
    const host = $('open-list');
    host.innerHTML = '';
    for (const o of state.openObligations) {
      const card = document.createElement('article');
      card.className = 'card';
      card.innerHTML = `
        <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;">
          <h3 style="margin:0;font-size:1rem;">${o.title}</h3>
          <span class="badge open">${o.status}</span>
        </div>
        <p style="font-family:ui-monospace,Menlo,monospace;font-size:0.82rem;margin:8px 0;">${o.statement}</p>
        <p style="font-size:0.84rem;opacity:0.85;margin:0;">${o.notes}</p>`;
      host.appendChild(card);
    }
  }

  function applyFilters() {
    const items = state.domainCache[state.currentDomain] || [];
    const q = ($('pa-search').value || '').trim().toLowerCase();
    const kind = $('pa-kind').value;
    const status = $('pa-status').value;
    state.filtered = items.filter((it) => {
      if (kind && it.kind !== kind) return false;
      if (status && it.status !== status) return false;
      if (q) {
        const hay = `${it.name} ${it.fullName} ${it.file} ${it.signature}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
    state.page = 0;
    renderTable();
  }

  function renderTable() {
    const tbody = $('pa-tbody');
    tbody.innerHTML = '';
    const start = state.page * state.pageSize;
    const slice = state.filtered.slice(start, start + state.pageSize);
    $('pa-match').textContent = `${state.filtered.length.toLocaleString('de-DE')} Treffer · Seite ${state.page + 1}/${Math.max(1, Math.ceil(state.filtered.length / state.pageSize))}`;
    for (const it of slice) {
      const tr = document.createElement('tr');
      tr.style.cursor = 'pointer';
      const cls = STATUS_CLASS[it.status] || '';
      tr.innerHTML = `
        <td><code>${it.name}</code></td>
        <td>${it.kind}</td>
        <td><span class="badge ${cls}">${it.status}</span></td>
        <td style="font-size:0.78rem;opacity:0.8;">${it.file.split('/').slice(-2).join('/')}:${it.line}</td>
        <td>${it.deps.length}</td>`;
      tr.onclick = () => selectTheorem(it);
      tbody.appendChild(tr);
    }
  }

  function ensurePlayerBundle(domain) {
    if (state.playerCache[domain]) return Promise.resolve(state.playerCache[domain]);
    return fetch(`data/proof-atlas/players/${encodeURIComponent(domain)}.json`)
      .then((r) => (r.ok ? r.json() : { players: {} }))
      .then((j) => { state.playerCache[domain] = j.players || {}; return state.playerCache[domain]; })
      .catch(() => { state.playerCache[domain] = {}; return {}; });
  }

  function renderDpStep() {
    const steps = state.dpSteps || [];
    if (!steps.length) return;
    const idx = Math.max(0, Math.min(steps.length - 1, state.dpIdx));
    state.dpIdx = idx;
    const st = steps[idx];
    if ($('dp-meta')) $('dp-meta').textContent = `Schritt ${idx + 1}/${steps.length} · Zeile ${st.line} · ${st.action}`;
    if ($('dp-code')) $('dp-code').textContent = st.code;
    if ($('dp-slider')) {
      $('dp-slider').max = String(Math.max(0, steps.length - 1));
      $('dp-slider').value = String(idx);
    }
  }

  function stopDpTimer() {
    if (state.dpTimer) { clearInterval(state.dpTimer); state.dpTimer = null; }
    if ($('dp-play')) $('dp-play').textContent = '▶';
  }

  function bindDpControls() {
    if ($('dp-prev') && !$('dp-prev').dataset.bound) {
      $('dp-prev').dataset.bound = '1';
      $('dp-prev').onclick = () => { stopDpTimer(); state.dpIdx = Math.max(0, state.dpIdx - 1); renderDpStep(); };
      $('dp-next').onclick = () => { stopDpTimer(); state.dpIdx = Math.min(state.dpSteps.length - 1, state.dpIdx + 1); renderDpStep(); };
      $('dp-reset').onclick = () => { stopDpTimer(); state.dpIdx = 0; renderDpStep(); };
      $('dp-slider').oninput = (e) => { stopDpTimer(); state.dpIdx = Number(e.target.value) || 0; renderDpStep(); };
      $('dp-play').onclick = () => {
        if (state.dpTimer) { stopDpTimer(); return; }
        $('dp-play').textContent = '⏸';
        state.dpTimer = setInterval(() => {
          if (state.dpIdx + 1 >= state.dpSteps.length) { stopDpTimer(); return; }
          state.dpIdx += 1;
          renderDpStep();
        }, 1200);
      };
    }
  }

  function renderDepButtons(hostId, depItems, fallbackIds, byId) {
    const host = $(hostId);
    if (!host) return;
    host.innerHTML = '';
    if (depItems && depItems.length) {
      for (const dep of depItems) {
        const target = dep.id ? byId.get(dep.id) : null;
        const btn = document.createElement('button');
        btn.className = 'nav-button';
        btn.style.margin = '2px 4px 2px 0';
        btn.textContent = target ? target.name : dep.name.split('.').slice(-1)[0];
        btn.title = dep.name;
        btn.onclick = () => { if (target) selectTheorem(target); };
        host.appendChild(btn);
      }
      return;
    }
    if (fallbackIds && fallbackIds.length) {
      for (const did of fallbackIds) {
        const target = byId.get(did);
        const btn = document.createElement('button');
        btn.className = 'nav-button';
        btn.style.margin = '2px 4px 2px 0';
        btn.textContent = target ? target.name : did;
        btn.onclick = () => { if (target) selectTheorem(target); };
        host.appendChild(btn);
      }
      return;
    }
    host.innerHTML = '<span style="opacity:0.7;font-size:0.84rem;">Keine intra-Repository-Abhängigkeiten in diesem Export.</span>';
  }

  function selectTheorem(it) {
    stopDpTimer();
    state.selected = it;
    history.replaceState(null, '', `#id=${encodeURIComponent(it.id)}`);
    $('det-title').textContent = it.fullName;
    $('det-meta').innerHTML = `
      <span class="badge ${STATUS_CLASS[it.status] || ''}">${it.status}</span>
      <span class="badge">${it.kind}</span>
      <span class="badge">${DOMAIN_LABELS[it.domain] || it.domain}</span>
      <span class="badge">Commit ${it.commit}</span>
      <span class="badge">SHA256 ${it.sha256}</span>`;
    $('det-sig').textContent = it.signature;
    $('det-file').textContent = `${it.file}:${it.line}`;
    $('det-gh').href = it.url;
    $('det-axioms').textContent = it.axioms ? `[${it.axioms.join(', ')}]` : 'nicht im lokalen compile.log (siehe Kernel-Export / quittung.json)';
    $('det-l1').textContent = it.hasDoc
      ? `Zu diesem Modul existiert eine erklärende Dokumentation im Repository beweise. Die Deklaration ${it.name} ist vom Typ „${it.kind}“ im Bereich ${DOMAIN_LABELS[it.domain] || it.domain}.`
      : `Indexierte Deklaration (${it.kind}) im Bereich ${DOMAIN_LABELS[it.domain] || it.domain}. Kuratierte Herleitung ist noch offen — der Quell-Taktik-Player unten zeigt die tatsächlichen Lean-Beweisschritte.`;
    if ($('det-l2')) $('det-l2').textContent = it.signature;

    const allLoaded = Object.values(state.domainCache).flat();
    const byId = new Map(allLoaded.map((x) => [x.id, x]));
    renderDepButtons('det-tdeps', null, [], byId);
    renderDepButtons('det-deps', null, it.deps, byId);
    drawDepGraph(it);

    ensurePlayerBundle(it.domain).then((bundle) => {
      if (state.selected !== it) return;
      const p = bundle[it.id];
      if (!p) {
        if ($('det-kstatus')) { $('det-kstatus').className = 'badge'; $('det-kstatus').textContent = 'Syntaktischer Index'; }
        if ($('det-kcounts')) $('det-kcounts').textContent = '';
        if ($('det-elab-wrap')) $('det-elab-wrap').style.display = 'none';
        if ($('det-player-box')) $('det-player-box').style.display = 'none';
        return;
      }
      if (p.kernelExported) {
        if ($('det-kstatus')) { $('det-kstatus').className = 'badge canonical'; $('det-kstatus').textContent = 'Kernel-Export (trustLevel 0)'; }
        if ($('det-kcounts')) $('det-kcounts').textContent = ` · ${p.typeDepsCount} Typ-Konstanten · ${p.proofDepsCount} Beweis-Konstanten · Vis: ${p.viz}`;
        if (p.axioms && p.axioms.length) $('det-axioms').textContent = `[${p.axioms.join(', ')}] (Kernel-DFS)`;
        if (p.elaboratedType && $('det-elab-wrap')) {
          $('det-elab-wrap').style.display = 'block';
          $('det-elab').textContent = p.elaboratedType;
        }
        renderDepButtons('det-tdeps', p.ownedTypeDeps, [], byId);
        renderDepButtons('det-deps', p.ownedProofDeps, it.deps, byId);
      } else {
        if ($('det-kstatus')) { $('det-kstatus').className = 'badge'; $('det-kstatus').textContent = 'Quell-Index (Kernel-Export ausstehend)'; }
        if ($('det-kcounts')) $('det-kcounts').textContent = ` · Vis: ${p.viz}`;
        if ($('det-elab-wrap')) $('det-elab-wrap').style.display = 'none';
      }
      if (p.steps && p.steps.length && $('det-player-box')) {
        $('det-player-box').style.display = 'block';
        if ($('dp-badge')) {
          $('dp-badge').className = 'badge tested';
          $('dp-badge').textContent = p.mode === 'tactic' ? 'Quell-Taktik-Player' : 'Term-Struktur-Player';
        }
        state.dpSteps = p.steps;
        state.dpIdx = 0;
        bindDpControls();
        renderDpStep();
      } else if ($('det-player-box')) {
        $('det-player-box').style.display = 'none';
      }
    });
  }

  function drawDepGraph(center) {
    const canvas = $('dep-canvas');
    if (!canvas || !center) return;
    const ctx = canvas.getContext('2d');
    const W = canvas.width, H = canvas.height;
    ctx.clearRect(0, 0, W, H);
    const allLoaded = Object.values(state.domainCache).flat();
    const byId = new Map(allLoaded.map((x) => [x.id, x]));
    const deps = (center.deps || []).map((id) => byId.get(id)).filter(Boolean).slice(0, 10);
    const cx = W / 2, cy = H / 2;

    // Edges
    ctx.strokeStyle = 'rgba(88,166,255,0.5)';
    ctx.lineWidth = 1.5;
    const nodes = [{ x: cx, y: cy, label: center.name, color: '#3fb950', r: 16 }];
    deps.forEach((d, i) => {
      const ang = (i / Math.max(1, deps.length)) * Math.PI * 2 - Math.PI / 2;
      const nx = cx + Math.cos(ang) * (W * 0.34);
      const ny = cy + Math.sin(ang) * (H * 0.35);
      ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(nx, ny); ctx.stroke();
      const col = d.status === 'OPEN_GATE' ? '#f85149' : (d.status === 'KERNEL_AUDITED' ? '#e3b341' : '#58a6ff');
      nodes.push({ x: nx, y: ny, label: d.name, color: col, r: 10 });
    });
    for (const n of nodes) {
      ctx.beginPath(); ctx.arc(n.x, n.y, n.r, 0, Math.PI * 2);
      ctx.fillStyle = n.color; ctx.fill();
      ctx.fillStyle = '#e6edf3'; ctx.font = '11px ui-monospace, Menlo, monospace';
      ctx.textAlign = 'center';
      ctx.fillText(n.label.slice(0, 26), n.x, n.y + n.r + 13);
    }
  }

  function renderPlayer() {
    const p = CURATED_PLAYERS[state.playerIdx];
    const s = p.steps[state.playerStep];
    $('pl-title').textContent = p.title;
    $('pl-status').textContent = p.status;
    $('pl-summary').textContent = p.summary;
    $('pl-step-lbl').textContent = `Schritt ${state.playerStep + 1} von ${p.steps.length}: ${s.label}`;
    $('pl-math').textContent = s.math;
    $('pl-note').textContent = s.note;
    $('pl-file').textContent = p.file;
    $('pl-file').href = `https://github.com/error-wtf/beweise/blob/${state.manifest ? state.manifest.commit : 'main'}/${p.file}`;
  }

  // PTATG Tensor Lab
  function updatePTATG() {
    const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97];
    const count = parseInt($('ptatg-n').value, 10);
    const sigma = parseFloat($('ptatg-sigma').value);
    $('ptatg-n-lbl').textContent = count;
    $('ptatg-s-lbl').textContent = sigma.toFixed(2);
    let prod = 1;
    const pts = [];
    for (let i = 0; i < count; i++) {
      prod *= 1 + Math.pow(primes[i], -2 * sigma);
      pts.push(prod);
    }
    $('ptatg-val').textContent = Number.isFinite(prod) ? prod.toExponential(4) : '∞';
    $('ptatg-regime').textContent = sigma > 0.5
      ? 'σ > 1/2: Euler-Produkt beschränkt (phasenblind!)'
      : 'σ ≤ 1/2: Norm divergent (phasenblind — kein RH-Beweis!)';
    const canvas = $('ptatg-canvas');
    const ctx = canvas.getContext('2d');
    const W = canvas.width, H = canvas.height;
    ctx.clearRect(0, 0, W, H);
    const maxLog = Math.max(0.5, ...pts.map((v) => Math.log10(Math.max(1, v))));
    ctx.strokeStyle = sigma > 0.5 ? '#3fb950' : '#f85149';
    ctx.lineWidth = 2.5;
    ctx.beginPath();
    pts.forEach((v, i) => {
      const x = 32 + (i / Math.max(1, pts.length - 1)) * (W - 48);
      const y = H - 24 - (Math.log10(Math.max(1, v)) / maxLog) * (H - 42);
      if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.stroke();
    ctx.fillStyle = '#8b949e'; ctx.font = '11px system-ui, sans-serif';
    ctx.fillText('log₁₀ ‖T_P(σ, t)‖² über Anzahl der Primzahlen |P|', 32, 16);
  }

  // Elementary Mellin Kernel Lab
  function updateElemMellin() {
    const re = parseFloat($('em-re').value);
    const im = parseFloat($('em-im').value);
    $('em-re-lbl').textContent = re.toFixed(2);
    $('em-im-lbl').textContent = im.toFixed(2);
    const A = 6 / 5, q = 5 / 4;
    const magS = Math.hypot(re, im);
    if (magS < 1e-6) {
      $('em-val').textContent = '0.000000 (s = 0)';
      $('em-status').textContent = 'Hebbare Nullstelle bei s = 0';
    } else {
      const qRe = Math.pow(q, re) * Math.cos(im * Math.log(q)) - 1;
      const qIm = Math.pow(q, re) * Math.sin(im * Math.log(q));
      const sqMag = qRe * qRe + qIm * qIm;
      const aMag = Math.pow(A, re);
      const val = (aMag * sqMag) / magS;
      $('em-val').textContent = val.toFixed(6);
      $('em-status').textContent = Math.abs(re) > 1e-6
        ? 'Re(s) ≠ 0 ⇒ exakt Ŵ_*(s) ≠ 0 (elemMellinClosed_ne_zero_of_re_ne_zero)'
        : 'Re(s) = 0 (imaginäre Achse)';
    }
    const canvas = $('em-canvas');
    const ctx = canvas.getContext('2d');
    const W = canvas.width, H = canvas.height;
    ctx.clearRect(0, 0, W, H);
    ctx.strokeStyle = '#58a6ff'; ctx.lineWidth = 2;
    ctx.beginPath();
    let maxV = 0.01;
    const vals = [];
    for (let i = 0; i <= 120; i++) {
      const xRe = -1 + (i / 120) * 2;
      const mS = Math.hypot(xRe, im);
      let v = 0;
      if (mS >= 1e-6) {
        const qr = Math.pow(q, xRe) * Math.cos(im * Math.log(q)) - 1;
        const qi = Math.pow(q, xRe) * Math.sin(im * Math.log(q));
        v = (Math.pow(A, xRe) * (qr * qr + qi * qi)) / mS;
      }
      vals.push([xRe, v]);
      if (v > maxV) maxV = v;
    }
    vals.forEach(([xRe, v], i) => {
      const px = 28 + ((xRe + 1) / 2) * (W - 44);
      const py = H - 22 - (v / maxV) * (H - 40);
      if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
    });
    ctx.stroke();
    // Marker at current re
    const mx = 28 + ((re + 1) / 2) * (W - 44);
    ctx.strokeStyle = '#e3b341'; ctx.beginPath(); ctx.moveTo(mx, 16); ctx.lineTo(mx, H - 22); ctx.stroke();
    ctx.fillStyle = '#8b949e'; ctx.font = '11px system-ui, sans-serif';
    ctx.fillText('|Ŵ_*(Re s + i·Im s)| für Re s ∈ [−1, 1]', 28, 14);
  }

  async function init() {
    state.manifest = await loadJSON('data/proof-atlas/manifest.json');
    const oo = await loadJSON('data/proof-atlas/open-obligations.json');
    state.openObligations = oo.items || [];
    renderDashboard();
    renderOpenObligations();

    // Populate player selector
    const psel = $('pl-select');
    CURATED_PLAYERS.forEach((p, idx) => {
      const opt = document.createElement('option');
      opt.value = idx;
      opt.textContent = p.title;
      psel.appendChild(opt);
    });
    psel.onchange = () => { state.playerIdx = parseInt(psel.value, 10); state.playerStep = 0; renderPlayer(); };
    $('pl-prev').onclick = () => { state.playerStep = Math.max(0, state.playerStep - 1); renderPlayer(); };
    $('pl-next').onclick = () => {
      const len = CURATED_PLAYERS[state.playerIdx].steps.length;
      state.playerStep = Math.min(len - 1, state.playerStep + 1);
      renderPlayer();
    };
    $('pl-reset').onclick = () => { state.playerStep = 0; renderPlayer(); };
    $('pl-play').onclick = () => {
      if (state.playerTimer) { clearInterval(state.playerTimer); state.playerTimer = null; $('pl-play').textContent = '▶ Auto'; return; }
      $('pl-play').textContent = '⏸ Pause';
      state.playerTimer = setInterval(() => {
        const len = CURATED_PLAYERS[state.playerIdx].steps.length;
        state.playerStep = (state.playerStep + 1) % len;
        renderPlayer();
      }, 2200);
    };
    renderPlayer();

    // Load initial domain
    await ensureDomain(state.currentDomain);
    applyFilters();
    if (state.filtered.length) selectTheorem(state.filtered[0]);

    $('pa-domain').onchange = async () => {
      state.currentDomain = $('pa-domain').value;
      await ensureDomain(state.currentDomain);
      applyFilters();
    };
    $('pa-search').oninput = applyFilters;
    $('pa-kind').onchange = applyFilters;
    $('pa-status').onchange = applyFilters;
    $('pa-prev').onclick = () => { if (state.page > 0) { state.page--; renderTable(); } };
    $('pa-next').onclick = () => {
      if ((state.page + 1) * state.pageSize < state.filtered.length) { state.page++; renderTable(); }
    };

    $('ptatg-n').oninput = updatePTATG;
    $('ptatg-sigma').oninput = updatePTATG;
    updatePTATG();

    $('em-re').oninput = updateElemMellin;
    $('em-im').oninput = updateElemMellin;
    updateElemMellin();
  }

  document.addEventListener('DOMContentLoaded', () => {
    init().catch((err) => {
      console.error(err);
      if ($('pa-match')) $('pa-match').textContent = `Fehler beim Laden: ${err.message}`;
    });
  });
})();
