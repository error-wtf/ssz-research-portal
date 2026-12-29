/* Complete Interactive Proof Atlas — backed by error-wtf/beweise data/proof-atlas/ */
(function () {
  const U = window.PAUtils;
  if (!U) throw new Error('proof-atlas-utils.js must be loaded before proof-atlas.js');
  const { esc, safeExternalUrl, safeCuratedPagePath, safeAnchor, safeCurationRecordPath, safeReviewEvidencePath, isHexHash, isFullSha256, parseDeepLink, deepLinkHash, idKeyedMap } = U;
  const $ = (id) => document.getElementById(id);
  const state = {
    manifest: null,
    openObligations: [],
    domainCache: new Map(),
    playerCache: new Map(),
    currentDomain: 'all',
    filtered: [],
    selected: null,
    page: 0,
    pageSize: 40,
    curatedPlayers: [],
    playerIdx: 0,
    playerStep: 0,
    playerTimer: null,
    dpSteps: [],
    dpIdx: 0,
    dpTimer: null,
  };

  const DOMAIN_LABELS = {
    'rh': 'RH & Primes',
    'ssz-v26-v27': 'SSZ V26/V27 Euler–Sagnac',
    'ssz-m1': 'SSZ M1 / T01–T09',
    'ssz-core': 'SSZ Carmen-Core',
    'ssz-versions': 'SSZ Model Versions',
    'mathverify': 'Mathverify Corrections',
    'other': 'Other Modules',
  };

  const STATUS_CLASS = {
    'STRENG_NANODA': 'canonical',
    'KERNEL_AUDITED': 'tested',
    'OPEN_GATE': 'open',
    'INDEXED': '',
  };

  async function loadJSON(url) {
    const r = await fetch(url);
    if (!r.ok) throw new Error(`HTTP ${r.status}: ${url}`);
    return r.json();
  }

  async function ensureDomain(dom) {
    if (dom === 'all') return (await Promise.all(Object.keys(DOMAIN_LABELS).map(ensureDomain))).flat();
    if (!state.domainCache.has(dom)) {
      const data = await loadJSON(`data/proof-atlas/domains/${encodeURIComponent(dom)}.json`);
      const items = data && Array.isArray(data.items) ? data.items : [];
      state.domainCache.set(dom, items);
    }
    return state.domainCache.get(dom);
  }

  function badge(text, cls) {
    const span = document.createElement('span');
    span.className = cls ? `badge ${cls}` : 'badge';
    span.textContent = text;
    return span;
  }

  function setText(id, value) {
    const el = $(id);
    if (el) el.textContent = value;
  }

  function renderDashboard() {
    const m = state.manifest;
    if (!m) return;
    setText('pa-commit', m.shortCommit);
    const commitUrl = safeExternalUrl(`${m.sourceRepo}/commit/${m.commit}`);
    const commitLink = $('pa-commit-link');
    if (commitLink) {
      if (commitUrl) commitLink.href = commitUrl;
      else commitLink.removeAttribute('href');
    }
    const checked = Object.values(m.indexed.byDomain).reduce((n, d) => n + d.nanoda, 0);
    setText('kpi-nanoda', checked.toLocaleString('en-US'));
    $('pa-status').querySelector('[value="STRENG_NANODA"]').textContent = 'Nanoda checked (' + checked.toLocaleString('en-US') + ')';
    setText('kpi-replay-mods', `Replay ${m.replayReceipt.completedAt.slice(0, 10)} · ${m.replayReceipt.nanodaTheorems.toLocaleString('en-US')} checks across ${m.replayReceipt.modules} modules`);
    setText('kpi-indexed', m.indexed.declarations.toLocaleString('en-US'));
    setText('kpi-files', `${m.indexed.leanFiles} Lean files · ${m.indexed.theoremsAndLemmas.toLocaleString('en-US')} thm/lem`);
    setText('kpi-edges', m.indexed.dependencyEdges.toLocaleString('en-US'));
    setText('kpi-gates', `${m.replayReceipt.intentionallyRedGates} red`);

    // Audited beweisversuche counts come from the manifest (derived from indexed
    // compile-log evidence by scripts/build_proof_atlas.py), never hardcoded here.
    const bv = m.beweisversucheAudited || {};
    const bvKeys = ['RH_A11', 'V26_SagnacClosure', 'T09_Vorarbeiten'];
    const bvSum = bvKeys.reduce((acc, key) => acc + ((bv[key] && bv[key].theorems) || 0), 0);
    setText('kpi-bv', bvSum.toLocaleString('en-US'));
    setText('kpi-bv-sub',
      `RH_A11 ${((bv.RH_A11 && bv.RH_A11.theorems) || 0)} · V26/27 ${((bv.V26_SagnacClosure && bv.V26_SagnacClosure.theorems) || 0)} · T09 ${((bv.T09_Vorarbeiten && bv.T09_Vorarbeiten.theorems) || 0)}`);
    const bvBasis = bvKeys.map((key) => bv[key] && bv[key].basis).filter(Boolean)[0];
    if (bvBasis && $('kpi-bv-sub')) $('kpi-bv-sub').title = bvBasis;

    // Dynamic headline numbers (no stale hardcoded counts in the static HTML).
    const decls = m.indexed.declarations;
    setText('pa-orbit-count', decls.toLocaleString('en-US'));
    setText('pa-decl-heading', `Search all ${decls.toLocaleString('en-US')} declarations & navigate recursively`);
    const domainSelect = $('pa-domain');
    if (domainSelect) {
      for (const opt of domainSelect.options) {
        if (opt.value === 'all') opt.textContent = 'All (' + decls.toLocaleString('en-US') + ')';
        const info = m.indexed.byDomain[opt.value];
        if (info) opt.textContent = `${DOMAIN_LABELS[opt.value] || opt.value} (${info.declarations.toLocaleString('en-US')})`;
      }
    }

    // Coverage table (DOM-built: no upstream string enters innerHTML unescaped).
    const tbody = $('cov-tbody');
    tbody.innerHTML = '';
    for (const [dom, info] of Object.entries(m.indexed.byDomain)) {
      const pct = info.declarations ? Math.round((info.documented / info.declarations) * 100) : 0;
      const tr = document.createElement('tr');
      const values = [
        { text: DOMAIN_LABELS[dom] || dom, strong: true },
        { text: String(info.declarations) },
        { text: String(info.thm_lemma) },
        { text: String(info.nanoda) },
        { text: String(info.kernel_audited) },
        { text: String(info.open_gate) },
        { text: `${info.documented} (${pct}%)` },
      ];
      for (const value of values) {
        const td = document.createElement('td');
        if (value.strong) {
          const strong = document.createElement('strong');
          strong.textContent = value.text;
          td.appendChild(strong);
        } else {
          td.textContent = value.text;
        }
        tr.appendChild(td);
      }
      tbody.appendChild(tr);
    }
  }

  function renderOpenObligations() {
    const host = $('open-list');
    host.innerHTML = '';
    for (const o of state.openObligations) {
      const card = document.createElement('article');
      card.className = 'card';
      const head = document.createElement('div');
      head.style.cssText = 'display:flex;justify-content:space-between;align-items:center;gap:8px;';
      const title = document.createElement('h3');
      title.style.cssText = 'margin:0;font-size:1rem;';
      title.textContent = o.title;
      head.appendChild(title);
      head.appendChild(badge(o.status, 'open'));
      const statement = document.createElement('p');
      statement.style.cssText = 'font-family:ui-monospace,Menlo,monospace;font-size:0.82rem;margin:8px 0;';
      statement.textContent = o.statement;
      const notes = document.createElement('p');
      notes.style.cssText = 'font-size:0.84rem;opacity:0.85;margin:0;';
      notes.textContent = o.notes;
      card.appendChild(head);
      card.appendChild(statement);
      card.appendChild(notes);
      host.appendChild(card);
    }
  }

  function applyFilters() {
    const items = state.currentDomain === 'all'
      ? Object.keys(DOMAIN_LABELS).flatMap(key => state.domainCache.get(key) || [])
      : state.domainCache.get(state.currentDomain) || [];
    const q = ($('pa-search').value || '').trim().toLowerCase();
    const kind = $('pa-kind').value;
    const status = $('pa-status').value;
    state.filtered = items.filter((it) => {
      if (kind && it.kind !== kind) return false;
      if (status === 'STRENG_NANODA') {
        if (!it.nanodaEvidence) return false;
      } else if (status && (it.status !== status || (status === 'INDEXED' && it.nanodaEvidence))) return false;
      if (q) {
        const hay = `${it.name} ${it.fullName} ${it.file} ${it.signature}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
    state.page = 0;
    $('det-title').closest('article').hidden = !state.filtered.length;
    renderTable();
    if (state.selected && !state.filtered.includes(state.selected) && state.filtered.length) {
      selectTheorem(state.filtered[0], false);
    }
  }

  function renderTable() {
    const tbody = $('pa-tbody');
    tbody.innerHTML = '';
    const start = state.page * state.pageSize;
    const slice = state.filtered.slice(start, start + state.pageSize);
    $('pa-match').textContent = `${state.filtered.length.toLocaleString('en-US')} results · Page ${state.page + 1}/${Math.max(1, Math.ceil(state.filtered.length / state.pageSize))}`;
    for (const it of slice) {
      const tr = document.createElement('tr');
      tr.style.cursor = 'pointer';
      const statusLabel = it.nanodaEvidence ? 'Nanoda ✓' : it.status;
      const cls = it.nanodaEvidence ? 'canonical' : STATUS_CLASS[it.status] || '';
      // esc() on every upstream-derived string interpolated into innerHTML.
      tr.innerHTML = `
        <td><code>${esc(it.name)}</code></td>
        <td>${esc(it.kind)}</td>
        <td><span class="badge ${esc(cls)}">${esc(statusLabel)}</span>${it.nanodaEvidence && it.status === 'KERNEL_AUDITED' ? ' <span class="badge tested">Kernel</span>' : ''}</td>
        <td style="font-size:0.78rem;opacity:0.8;">${esc(it.file.split('/').slice(-2).join('/'))}:${esc(it.line)}</td>
        <td>${esc(it.deps.length)}</td>`;
      tr.onclick = () => selectTheorem(it);
      tbody.appendChild(tr);
    }
  }

  function ensurePlayerBundle(domain) {
    if (state.playerCache.has(domain)) return Promise.resolve(state.playerCache.get(domain));
    return fetch(`data/proof-atlas/players/${encodeURIComponent(domain)}.json`)
      .then((r) => (r.ok ? r.json() : { players: {} }))
      .then((j) => {
        const bundle = idKeyedMap(j && j.players);
        state.playerCache.set(domain, bundle);
        return bundle;
      })
      .catch(() => {
        const empty = new Map();
        state.playerCache.set(domain, empty);
        return empty;
      });
  }

  function renderDpStep() {
    const steps = state.dpSteps || [];
    if (!steps.length) return;
    const idx = Math.max(0, Math.min(steps.length - 1, state.dpIdx));
    state.dpIdx = idx;
    const st = steps[idx];
    if ($('dp-meta')) $('dp-meta').textContent = `Step ${idx + 1}/${steps.length} · line ${st.line} · ${st.action}`;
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
    host.innerHTML = '<span style="opacity:0.7;font-size:0.84rem;">No uniquely matched targets in the current graph.</span>';
  }

  /* A curated page link is shown only when the player bundle carries a source
     hash that matches the currently indexed declaration (fail closed) and the
     detailPage path is a safe relative .html path. */
  function curatedPageHref(p, item) {
    if (!p || !p.curatedPage || !p.curatedPage.path) return '';
    if (!isHexHash(p.curatedSourceHash) || p.curatedSourceHash !== item.sha256) return '';
    if (item.fullSourceSha256) {
      if (!isFullSha256(p.curatedFullSourceHash) || p.curatedFullSourceHash !== item.fullSourceSha256) return '';
    }
    const path = safeCuratedPagePath(p.curatedPage.path);
    if (!path) return '';
    const anchor = safeAnchor(p.curatedPage.anchor);
    return path + (anchor ? `#${anchor}` : '');
  }

  function selectTheorem(it, updateHash = true) {
    stopDpTimer();
    state.selected = it;
    if (updateHash) history.replaceState(null, '', deepLinkHash(it.id));
    $('det-title').textContent = it.fullName;
    const meta = $('det-meta');
    meta.innerHTML = '';
    if (it.nanodaEvidence) {
      const link = document.createElement('a');
      link.textContent = 'Nanoda checked ↗';
      link.className = 'badge canonical';
      link.href = 'https://github.com/error-wtf/beweise/blob/' + state.manifest.commit + '/' + it.nanodaEvidence.split('/').map(encodeURIComponent).join('/');
      link.target = '_blank';
      link.rel = 'noopener noreferrer';
      meta.appendChild(link);
    }
    if (!it.nanodaEvidence || it.status !== 'INDEXED') meta.appendChild(badge(it.status, STATUS_CLASS[it.status] || ''));
    meta.appendChild(badge(it.kind));
    meta.appendChild(badge(DOMAIN_LABELS[it.domain] || it.domain));
    meta.appendChild(badge(`Commit ${it.commit}`));
    meta.appendChild(badge(`SHA256 ${it.sha256}`));
    $('det-sig').textContent = it.signature;
    $('det-file').textContent = `${it.file}:${it.line}`;
    const ghUrl = safeExternalUrl(it.url); // https only for external source links
    const ghLink = $('det-gh');
    if (ghUrl) ghLink.href = ghUrl;
    else ghLink.removeAttribute('href');
    $('det-axioms').textContent = it.axioms ? `[${it.axioms.join(', ')}]` : 'not in local compile.log (see kernel export / quittung.json)';
    $('det-l1').textContent = it.hasDoc
      ? `Documentation for this module exists in the beweise repository. That is module-level documentation, not a verified declaration-specific derivation for ${it.name}.`
      : `Indexed declaration (${it.kind}) in domain ${DOMAIN_LABELS[it.domain] || it.domain}. A curated derivation is still open; the optional source stepping below is not a mathematically verified explanation.`;
    if ($('det-l2')) $('det-l2').textContent = it.signature;
    if ($('det-curated')) $('det-curated').textContent = '';

    const allLoaded = Array.from(state.domainCache.values()).flat();
    const byId = new Map(allLoaded.map((x) => [x.id, x]));
    renderDepButtons('det-tdeps', null, [], byId);
    renderDepButtons('det-deps', null, [], byId);
    drawDepGraph(it);

    ensurePlayerBundle(it.domain).then((bundle) => {
      if (state.selected !== it) return;
      const p = bundle.get(it.id);
      if (!p) {
        if ($('det-kstatus')) { $('det-kstatus').className = 'badge'; $('det-kstatus').textContent = 'Syntactic index'; }
        if ($('det-kcounts')) $('det-kcounts').textContent = '';
        if ($('det-elab-wrap')) $('det-elab-wrap').style.display = 'none';
        if ($('det-player-box')) $('det-player-box').style.display = 'none';
        return;
      }
      const curatedHref = curatedPageHref(p, it);
      if (curatedHref && $('det-curated')) {
        const host = $('det-curated');
        const link = document.createElement('a');
        link.href = curatedHref;
        link.textContent = 'Open curated individual proof page with derivation, visualization, and Proof Player →';
        host.appendChild(link);
      }
      if (p.kernelExported) {
        if ($('det-kstatus')) { $('det-kstatus').className = 'badge canonical'; $('det-kstatus').textContent = it.depEvidence === 'kernel-direct' ? 'Kernel export · source hash matched' : 'Source record present · graph mapping ambiguous'; }
        if ($('det-kcounts')) $('det-kcounts').textContent = ` · ${p.typeDepsCount} type constants · ${p.proofDepsCount} proof constants · viz suggestion: ${p.viz} (not individually verified)`;
        if (p.axioms && p.axioms.length) $('det-axioms').textContent = `[${p.axioms.join(', ')}] (kernel DFS)`;
        if (p.elaboratedType && $('det-elab-wrap')) {
          $('det-elab-wrap').style.display = 'block';
          $('det-elab').textContent = p.elaboratedType;
        }
        renderDepButtons('det-tdeps', p.ownedTypeDeps, [], byId);
        renderDepButtons('det-deps', p.ownedProofDeps, [], byId);
      } else {
        if ($('det-kstatus')) { $('det-kstatus').className = 'badge'; $('det-kstatus').textContent = 'Source index (kernel export pending)'; }
        if ($('det-kcounts')) $('det-kcounts').textContent = ` · viz suggestion: ${p.viz} (not individually verified)`;
        if ($('det-elab-wrap')) $('det-elab-wrap').style.display = 'none';
      }
      if (p.steps && p.steps.length && $('det-player-box')) {
        $('det-player-box').style.display = 'block';
        if ($('dp-badge')) {
          $('dp-badge').className = 'badge';
          $('dp-badge').textContent = p.mode === 'tactic' ? 'Source stepping · not curated' : 'Term stepping · not curated';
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
    const allLoaded = Array.from(state.domainCache.values()).flat();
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

  /* Curated proof player, fully data-driven: only versioned curation records
     from data/proof-atlas/curation-index.json whose source hash is current for
     the indexed declaration are offered, and each station links to the actual
     individual curated page. Hardcoded step lists are never shown as curated. */
  async function loadCuratedPlayers() {
    let index = null;
    try {
      index = await loadJSON('data/proof-atlas/curation-index.json');
    } catch (error) {
      return [];
    }
    const entries = (index && Array.isArray(index.items) ? index.items : [])
      .filter((entry) => entry && entry.current === true);
    const players = new Array(entries.length);
    const domains = new Map();
    const evidenceCache = new Map();
    async function loadPlayer(entry, position) {
      const recordPath = safeCurationRecordPath(entry.record);
      const pagePath = entry.detailPage ? safeCuratedPagePath(entry.detailPage.path) : '';
      const anchor = entry.detailPage ? safeAnchor(entry.detailPage.anchor) : '';
      if (!recordPath || !pagePath || !Object.hasOwn(DOMAIN_LABELS, entry.domain)) return;
      try {
        // Bind the index and record to the live declaration, not merely to
        // hashes copied into curation-index.json. ensureDomain populates the
        // same Map used by the table, so each domain is fetched at most once.
        if (!domains.has(entry.domain)) domains.set(entry.domain, ensureDomain(entry.domain));
        const items = await domains.get(entry.domain);
        const declaration = items.find((item) => item && item.id === entry.id);
        if (!declaration) return;
        const liveHash = declaration.sha256;
        const liveFull = declaration.fullSourceSha256 || '';
        if (!isHexHash(liveHash) || entry.sourceHash !== liveHash ||
            entry.declarationSha256 !== liveHash) return;
        if (liveFull && (!isFullSha256(liveFull) || !liveFull.startsWith(liveHash) ||
            entry.declarationFullSha256 !== liveFull)) return;
        if (!liveFull && entry.declarationFullSha256) return;

        const record = await loadJSON(recordPath);
        if (!record || record.id !== entry.id || record.sourceHash !== liveHash) return;
        const recordFull = record.fullSourceSha256 || '';
        if ((entry.fullSourceSha256 || '') !== recordFull) return;
        if (liveFull) {
          if (recordFull !== liveFull) return;
        } else if (recordFull && (!isFullSha256(recordFull) || !recordFull.startsWith(liveHash))) {
          return;
        }
        const steps = Array.isArray(record.derivation)
          ? record.derivation.filter((step) => typeof step === 'string' && step.trim())
          : [];
        if (!steps.length) return;

        // The badge requires both the worker-evaluated 14-field result and a
        // currently loadable independent review. Raw record.derivationVerified
        // alone is never sufficient.
        const review = record.review && typeof record.review === 'object' ? record.review : {};
        const reviewer = typeof entry.reviewer === 'string' ? entry.reviewer.trim() : '';
        const evidencePath = entry.reviewEvidence
          ? safeReviewEvidencePath(entry.reviewEvidence.path) : '';
        const recordEvidencePath = typeof review.evidence === 'string'
          ? review.evidence : (review.evidence && review.evidence.path);
        let independentlyVerified = false;
        if (entry.derivationVerified === true && record.derivationVerified === true &&
            entry.reviewStatus === 'verified' && review.status === 'verified' &&
            reviewer && typeof review.reviewer === 'string' && review.reviewer.trim() &&
            review.reviewer === entry.reviewer && evidencePath &&
            recordEvidencePath === evidencePath) {
          try {
            if (!evidenceCache.has(evidencePath)) {
              evidenceCache.set(evidencePath, fetch(evidencePath).then(async (response) => {
                if (!response.ok) return false;
                return Boolean((await response.text()).trim());
              }).catch(() => false));
            }
            independentlyVerified = await evidenceCache.get(evidencePath);
          } catch (error) {
            independentlyVerified = false;
          }
        }
        players[position] = {
          id: entry.id,
          title: declaration.fullName || record.fullName || entry.fullName || entry.id,
          status: independentlyVerified
            ? (review.reviewType === 'internal-agent'
              ? 'CURATED · INTERNAL SECOND REVIEW'
              : 'CURATED · DERIVATION INDEPENDENTLY VERIFIED')
            : 'CURATED · REVIEW OPEN',
          summary: typeof record.explanation === 'string' ? record.explanation : '',
          note: typeof record.scopeNote === 'string' ? record.scopeNote : '',
          steps,
          pageHref: pagePath + (anchor ? `#${anchor}` : ''),
        };
      } catch (error) {
        // Unreadable or invalid record: skip it rather than showing unverified content.
      }
    }
    // Keep requests bounded and preserve the index order across concurrent loads.
    let cursor = 0;
    async function consume() {
      while (cursor < entries.length) {
        const position = cursor++;
        await loadPlayer(entries[position], position);
      }
    }
    await Promise.all(Array.from({ length: Math.min(12, entries.length) }, consume));
    return players.filter(Boolean);
  }

  function stopPlayerTimer() {
    if (state.playerTimer) { clearInterval(state.playerTimer); state.playerTimer = null; }
    if ($('pl-play')) $('pl-play').textContent = '▶ Auto';
  }

  function renderPlayer() {
    const players = state.curatedPlayers;
    if (!players.length) {
      setText('pl-status', '—');
      setText('pl-title', 'No current curated derivations');
      setText('pl-summary', 'The player displays only versioned curation records whose source hash matches the indexed declaration. Currently no record is current or loadable; see data/proof-atlas/curation-index.json.');
      setText('pl-step-lbl', '');
      setText('pl-math', '');
      setText('pl-note', '');
      const fileLink = $('pl-file');
      if (fileLink) { fileLink.removeAttribute('href'); fileLink.textContent = 'Open curated proof page →'; }
      for (const id of ['pl-prev', 'pl-next', 'pl-play', 'pl-reset']) {
        const btn = $(id);
        if (btn) btn.disabled = true;
      }
      return;
    }
    for (const id of ['pl-prev', 'pl-next', 'pl-play', 'pl-reset']) {
      const btn = $(id);
      if (btn) btn.disabled = false;
    }
    state.playerIdx = Math.max(0, Math.min(players.length - 1, state.playerIdx));
    const p = players[state.playerIdx];
    state.playerStep = Math.max(0, Math.min(p.steps.length - 1, state.playerStep));
    const step = p.steps[state.playerStep];
    setText('pl-title', p.title);
    setText('pl-status', p.status);
    setText('pl-summary', p.summary);
    setText('pl-step-lbl', `Step ${state.playerStep + 1} of ${p.steps.length}`);
    setText('pl-math', step);
    setText('pl-note', p.note);
    const fileLink = $('pl-file');
    if (fileLink) {
      fileLink.href = p.pageHref; // validated relative .html path
      fileLink.textContent = 'Open curated proof page →';
    }
  }

  async function setupCuratedPlayer() {
    state.curatedPlayers = await loadCuratedPlayers();
    const psel = $('pl-select');
    if (psel) {
      psel.innerHTML = '';
      state.curatedPlayers.forEach((p, idx) => {
        const opt = document.createElement('option');
        opt.value = String(idx);
        opt.textContent = p.title;
        psel.appendChild(opt);
      });
      psel.onchange = () => { stopPlayerTimer(); state.playerIdx = parseInt(psel.value, 10) || 0; state.playerStep = 0; renderPlayer(); };
    }
    if ($('pl-prev')) $('pl-prev').onclick = () => { stopPlayerTimer(); state.playerStep = Math.max(0, state.playerStep - 1); renderPlayer(); };
    if ($('pl-next')) $('pl-next').onclick = () => {
      stopPlayerTimer();
      const p = state.curatedPlayers[state.playerIdx];
      if (!p) return;
      state.playerStep = Math.min(p.steps.length - 1, state.playerStep + 1);
      renderPlayer();
    };
    if ($('pl-reset')) $('pl-reset').onclick = () => { stopPlayerTimer(); state.playerStep = 0; renderPlayer(); };
    if ($('pl-play')) $('pl-play').onclick = () => {
      if (state.playerTimer) { stopPlayerTimer(); return; }
      const p = state.curatedPlayers[state.playerIdx];
      if (!p) return;
      $('pl-play').textContent = '⏸ Pause';
      state.playerTimer = setInterval(() => {
        const current = state.curatedPlayers[state.playerIdx];
        if (!current) { stopPlayerTimer(); return; }
        state.playerStep = (state.playerStep + 1) % current.steps.length;
        renderPlayer();
      }, 2200);
    };
    renderPlayer();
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
      ? 'σ > 1/2: Euler product bounded (phase-blind!)'
      : 'σ ≤ 1/2: norm divergent (phase-blind — not an RH proof!)';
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
    ctx.fillText('log₁₀ ‖T_P(σ, t)‖² vs. number of primes |P|', 32, 16);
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
      $('em-status').textContent = 'Removable zero at s = 0';
    } else {
      const qRe = Math.pow(q, re) * Math.cos(im * Math.log(q)) - 1;
      const qIm = Math.pow(q, re) * Math.sin(im * Math.log(q));
      const sqMag = qRe * qRe + qIm * qIm;
      const aMag = Math.pow(A, re);
      const val = (aMag * sqMag) / magS;
      $('em-val').textContent = val.toFixed(6);
      $('em-status').textContent = Math.abs(re) > 1e-6
        ? 'Re(s) ≠ 0 ⇒ exact Ŵ_*(s) ≠ 0 (elemMellinClosed_ne_zero_of_re_ne_zero)'
        : 'Re(s) = 0 (imaginary axis)';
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
    ctx.fillText('|Ŵ_*(Re s + i·Im s)| for Re s ∈ [−1, 1]', 28, 14);
  }

  async function init() {
    state.manifest = await loadJSON('data/proof-atlas/manifest.json');
    const oo = await loadJSON('data/proof-atlas/open-obligations.json');
    state.openObligations = oo.items || [];
    renderDashboard();
    renderOpenObligations();
    // The curated player can finish independently of the explorer.
    await ensureDomain('all');
    setupCuratedPlayer().catch(err => console.error(err));

    // Load initial domain or a deep-linked declaration from the home-page search.
    // Canonical deep links are "#id=<encoded>"; legacy bare "#<encoded>" links
    // are accepted as well (see PAUtils.parseDeepLink).
    const linkedId = parseDeepLink(location.hash);
    let linked = null;
    let linkedDomain = '';
    if (linkedId) {
      for (const domain of Object.keys(DOMAIN_LABELS)) {
        const items = await ensureDomain(domain);
        const match = items.find(item => item.id === linkedId);
        if (match) {
          linked = match;
          linkedDomain = domain;
          break;
        }
      }
    }
    if (linked) {
      state.currentDomain = linkedDomain;
      $('pa-domain').value = linkedDomain;
      applyFilters();
      selectTheorem(linked);
    } else {
      // Empty, unknown and non-declaration fragments (including #main) all
      // retain the normal default-domain explorer instead of blanking it.
      await ensureDomain(state.currentDomain);
      applyFilters();
      if (state.filtered.length) selectTheorem(state.filtered[0], false);
    }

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
      if ($('pa-match')) $('pa-match').textContent = `Error loading: ${err.message}`;
    });
  });
})();
