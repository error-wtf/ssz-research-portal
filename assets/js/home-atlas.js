/* Public home-page Proof Atlas: full declaration search with honest curation labels. */
(function () {
  const U = window.PAUtils;
  if (!U) throw new Error('proof-atlas-utils.js must be loaded before home-atlas.js');
  const { esc, isHexHash, isFullSha256, safeExternalUrl, safeCuratedPagePath, safeAnchor, deepLinkHash, idKeyedMap } = U;
  const $ = id => document.getElementById(id);
  const state = {
    manifest: null, queue: null, curation: new Map(), domains: new Map(), items: [], filtered: [],
    domain: '', status: '', query: '', page: 0, pageSize: 25, selected: null,
    players: new Map(), steps: [], step: 0, timer: null,
  };
  const DOMAIN_LABELS = {
    rh: 'RH & Zahlentheorie', 'ssz-v26-v27': 'SSZ V26/V27 · Euler–Sagnac',
    'ssz-m1': 'SSZ M1 · Variationsrechnung', 'ssz-core': 'SSZ Carmen-Core',
    'ssz-versions': 'SSZ Modellversionen', mathverify: 'Mathverify-Korrekturen', other: 'Weitere Mathematik',
  };
  const fmt = value => Number(value || 0).toLocaleString('de-DE');
  async function json(url, optional = false) {
    const response = await fetch(url);
    if (!response.ok) {
      if (optional && response.status === 404) return null;
      throw new Error(`HTTP ${response.status}: ${url}`);
    }
    return response.json();
  }
  /* Validated relative path of a curated detail page ("" when unsafe). */
  function pagePath(record) {
    if (!record || !record.detailPage) return '';
    const path = safeCuratedPagePath(record.detailPage.path);
    if (!path) return '';
    const anchor = safeAnchor(record.detailPage.anchor);
    return path + (anchor ? `#${anchor}` : '');
  }
  /* A curation record counts as current for an item only when its source hash
     is nonempty, marked current by the ingest worker, and matches the actual
     indexed declaration hashes (fail closed on any mismatch). */
  function currentCuration(item) {
    const record = state.curation.get(item.id);
    if (!record || record.current !== true) return null;
    if (!isHexHash(record.sourceHash) || record.sourceHash !== item.sha256) return null;
    if (record.declarationSha256 !== item.sha256) return null;
    const itemFull = item.fullSourceSha256 || '';
    if (itemFull) {
      if (!isFullSha256(itemFull)) return null;
      if (record.fullSourceSha256 !== itemFull) return null;
      if (record.declarationFullSha256 !== itemFull) return null;
    }
    return record;
  }
  function renderMeta(deployment) {
    const m = state.manifest, q = state.queue;
    $('home-atlas-commit').textContent = m.shortCommit || m.commit.slice(0, 7);
    const commitUrl = safeExternalUrl(`${m.sourceRepo}/commit/${m.commit}`);
    if (commitUrl) $('home-atlas-commit').href = commitUrl;
    else $('home-atlas-commit').removeAttribute('href');
    $('home-atlas-generated').textContent = new Date(m.generatedAt).toLocaleString('de-DE');
    $('home-atlas-published').textContent = deployment && deployment.publishedAt
      ? new Date(deployment.publishedAt).toLocaleString('de-DE') : 'wird beim nächsten Pages-Deployment geschrieben';
    $('home-atlas-portal-commit').textContent = deployment && deployment.portalCommit
      ? deployment.portalCommit.slice(0, 7) : 'noch nicht deployment-verifiziert';
    const metrics = [
      ['home-atlas-decls', q?.totalDeclarations ?? m.indexed.declarations, 'indexierte Deklarationen'],
      ['home-atlas-thms', m.indexed.theoremsAndLemmas, 'Theoreme & Lemmata'],
      ['home-atlas-types', q?.fieldTotals?.type_verified ?? 0, 'exakte Kernel-Typen'],
      ['home-atlas-deps', m.indexed.dependencyEdges, 'direkte Kernelkanten'],
      ['home-atlas-curated', q?.fieldTotals?.detail_page ?? 0, 'individuelle Kurationsseiten'],
      ['home-atlas-reviewed', q?.fieldTotals?.derivation_verified ?? 0, 'geprüfte Herleitungen'],
      ['home-atlas-full', q?.fullyComplete14of14 ?? 0, 'vollständig 14/14'],
      ['home-atlas-open', m.openObligationsCount ?? 0, 'offene Forschungsfelder'],
    ];
    metrics.forEach(([id, value, label]) => {
      $(id).textContent = fmt(value);
      $(id).nextElementSibling.textContent = label;
    });
    if (q) {
      const sourcePlayers = q.sourceDerivedPlayersBuilt
        ?? q.genericPlaceholderCounts?.sourceDerivedPlayersNotCountedAsCurated ?? 0;
      const suggestedVisualizations = q.genericPlaceholderCounts
        ?.suggestedVisualizationsNotCountedAsIndividual ?? 0;
      $('home-atlas-honesty').textContent =
        `${fmt(sourcePlayers)} Quell-Stepper und ${fmt(suggestedVisualizations)} Visualisierungsvorschläge werden ausdrücklich nicht als kuratierte Einzelarbeiten gezählt.`;
    }
  }
  function renderDomains() {
    const host = $('home-atlas-domains');
    const select = $('home-atlas-domain');
    host.innerHTML = ''; select.innerHTML = '<option value="">Alle Fachgebiete</option>';
    Object.entries(state.manifest.indexed.byDomain).forEach(([domain, info]) => {
      const option = document.createElement('option'); option.value = domain;
      option.textContent = `${DOMAIN_LABELS[domain] || domain} (${fmt(info.declarations)})`;
      select.appendChild(option);
      const button = document.createElement('button');
      button.type = 'button'; button.className = 'home-atlas-domain'; button.dataset.domain = domain;
      button.innerHTML = `<strong>${esc(DOMAIN_LABELS[domain] || domain)}</strong><small>${fmt(info.declarations)} Deklarationen · ${fmt(info.thm_lemma)} Thm/Lem</small><small>${fmt(info.nanoda)} Nanoda · ${fmt(info.kernel_audited)} Kernel · ${fmt(info.open_gate)} offen</small>`;
      button.onclick = () => {
        state.domain = state.domain === domain ? '' : domain;
        select.value = state.domain; state.page = 0;
        document.querySelectorAll('.home-atlas-domain').forEach(b => b.classList.toggle('active', b.dataset.domain === state.domain));
        applyFilters();
      };
      host.appendChild(button);
    });
  }
  function applyFilters() {
    const query = state.query.trim().toLowerCase();
    state.filtered = state.items.filter(item => {
      if (state.domain && item.domain !== state.domain) return false;
      if (state.status && item.status !== state.status) return false;
      if (query) {
        const haystack = `${item.name} ${item.fullName} ${item.file} ${item.signature} ${item.kind}`.toLowerCase();
        if (!haystack.includes(query)) return false;
      }
      return true;
    });
    state.filtered.sort((a, b) => {
      const curated = Number(Boolean(currentCuration(b))) - Number(Boolean(currentCuration(a)));
      return curated || a.domain.localeCompare(b.domain) || a.name.localeCompare(b.name);
    });
    state.page = 0; renderResults();
  }
  function renderResults() {
    const host = $('home-atlas-results'); host.innerHTML = '';
    const start = state.page * state.pageSize;
    const slice = state.filtered.slice(start, start + state.pageSize);
    $('home-atlas-match').textContent = `${fmt(state.filtered.length)} Treffer · Seite ${state.page + 1}/${Math.max(1, Math.ceil(state.filtered.length / state.pageSize))}`;
    if (!slice.length) host.innerHTML = '<p class="muted">Keine Deklaration erfüllt diese Filter.</p>';
    slice.forEach(item => {
      const button = document.createElement('button');
      button.type = 'button'; button.className = 'home-atlas-result';
      if (state.selected && state.selected.id === item.id) button.classList.add('active');
      // The 'kuratiert' badge appears only for a nonempty, current source hash.
      const curated = currentCuration(item);
      button.innerHTML = `<code>${esc(item.name)}</code> ${curated ? '<span class="badge canonical">kuratiert</span>' : ''}<small>${esc(item.kind)} · ${esc(item.status)} · ${esc(DOMAIN_LABELS[item.domain] || item.domain)}</small><small>${esc(item.file)}:${esc(item.line)}</small>`;
      button.onclick = () => selectItem(item);
      host.appendChild(button);
    });
    $('home-atlas-prev').disabled = state.page === 0;
    $('home-atlas-next').disabled = start + state.pageSize >= state.filtered.length;
  }
  function stopPlayer() {
    if (state.timer) { clearInterval(state.timer); state.timer = null; }
    const play = $('home-atlas-play'); if (play) play.textContent = '▶';
  }
  function renderPlayerStep() {
    if (!state.steps.length) return;
    state.step = Math.max(0, Math.min(state.steps.length - 1, state.step));
    const step = state.steps[state.step];
    $('home-atlas-step-meta').textContent = `Quell-Schritt ${state.step + 1}/${state.steps.length} · Zeile ${step.line} · ${step.action} · nicht kuratiert`;
    $('home-atlas-step-code').textContent = step.code;
    $('home-atlas-step-slider').max = String(state.steps.length - 1);
    $('home-atlas-step-slider').value = String(state.step);
  }
  function bindPlayer() {
    if ($('home-atlas-prev-step').dataset.bound) return;
    $('home-atlas-prev-step').dataset.bound = '1';
    $('home-atlas-prev-step').onclick = () => { stopPlayer(); state.step--; renderPlayerStep(); };
    $('home-atlas-next-step').onclick = () => { stopPlayer(); state.step++; renderPlayerStep(); };
    $('home-atlas-reset-step').onclick = () => { stopPlayer(); state.step = 0; renderPlayerStep(); };
    $('home-atlas-step-slider').oninput = event => { stopPlayer(); state.step = Number(event.target.value); renderPlayerStep(); };
    $('home-atlas-play').onclick = () => {
      if (state.timer) { stopPlayer(); return; }
      $('home-atlas-play').textContent = '⏸';
      state.timer = setInterval(() => {
        if (state.step >= state.steps.length - 1) { stopPlayer(); return; }
        state.step++; renderPlayerStep();
      }, 1200);
    };
  }
  async function playerBundle(domain) {
    if (state.players.has(domain)) return state.players.get(domain);
    const data = await json(`data/proof-atlas/players/${encodeURIComponent(domain)}.json`, true);
    const bundle = idKeyedMap(data && data.players);
    state.players.set(domain, bundle);
    return bundle;
  }
  async function selectItem(item) {
    state.selected = item; stopPlayer(); state.steps = []; state.step = 0;
    renderResults();
    $('home-atlas-detail-empty').style.display = 'none';
    $('home-atlas-detail-content').style.display = 'block';
    $('home-atlas-detail-title').textContent = item.fullName || item.name;
    $('home-atlas-detail-status').textContent = `${item.kind} · ${item.status} · ${DOMAIN_LABELS[item.domain] || item.domain}`;
    $('home-atlas-detail-signature').textContent = item.signature || 'Keine Signatur im Index';
    $('home-atlas-detail-file').textContent = `${item.file}:${item.line}`;
    // Only http(s) source links are honoured; anything else loses its href.
    const sourceUrl = safeExternalUrl(item.url, { allowHttp: true });
    const sourceLink = $('home-atlas-detail-source');
    if (sourceUrl) sourceLink.href = sourceUrl;
    else sourceLink.removeAttribute('href');
    $('home-atlas-detail-atlas').href = `proof-atlas.html${deepLinkHash(item.id)}`;
    const curated = currentCuration(item);
    const curatedPath = curated ? pagePath(curated) : '';
    const curatedHost = $('home-atlas-detail-curated'); curatedHost.innerHTML = '';
    $('home-atlas-frame').style.display = 'none'; $('home-atlas-frame').src = 'about:blank';
    $('home-atlas-preview').style.display = 'none';
    $('home-atlas-preview').onclick = null;
    if (curated && curatedPath) {
      const link = document.createElement('a'); link.href = curatedPath; link.textContent = 'Vollständige individuelle Beweisseite öffnen →';
      curatedHost.appendChild(link);
      $('home-atlas-preview').style.display = 'inline-block';
      $('home-atlas-preview').onclick = () => {
        const frame = $('home-atlas-frame');
        frame.style.display = frame.style.display === 'none' ? 'block' : 'none';
        // iframe.src is only ever assigned the validated relative .html path.
        if (frame.style.display === 'block' && !frame.src.endsWith(curatedPath)) frame.src = curatedPath;
      };
    } else {
      curatedHost.textContent = 'Noch keine individuell kuratierte Mathematische Einzelseite; Quell-Stepping ist keine solche Kuration.';
    }
    const deps = $('home-atlas-detail-deps'); deps.innerHTML = '';
    (item.deps || []).slice(0, 12).forEach(id => {
      const li = document.createElement('li');
      const target = state.items.find(d => d.id === id);
      const link = document.createElement('a');
      link.textContent = target?.fullName || id;
      link.href = 'proof-atlas.html' + deepLinkHash(id);
      li.appendChild(link);
      deps.appendChild(li);
    });
    if (!(item.deps || []).length) deps.innerHTML = '<li>Keine eindeutig zugeordneten direkten Kernelkanten im aktuellen Graphen.</li>';
    try {
      const bundle = await playerBundle(item.domain);
      if (!state.selected || state.selected.id !== item.id) return;
      const player = bundle.get(item.id);
      const box = $('home-atlas-player-box');
      if (player && player.steps && player.steps.length) {
        box.style.display = 'block'; state.steps = player.steps; state.step = 0;
        $('home-atlas-player-label').textContent = player.playerStatus === 'source-derived-not-curated'
          ? 'Quell-Stepping · keine kuratierte mathematische Herleitung' : 'Proof Player';
        $('home-atlas-viz-note').textContent = `Visualisierungsvorschlag: ${player.viz || 'keiner'} · nicht als individuelle Visualisierung gewertet`;
        bindPlayer(); renderPlayerStep();
      } else {
        box.style.display = 'none';
        $('home-atlas-viz-note').textContent = 'Kein Quell-Stepper und keine individuelle Visualisierung vorhanden.';
      }
    } catch (error) {
      $('home-atlas-viz-note').textContent = `Player konnte nicht geladen werden: ${error.message}`;
    }
  }
  function renderOpen(items) {
    const host = $('home-atlas-obligations'); host.innerHTML = '';
    items.forEach(item => {
      const article = document.createElement('article');
      article.innerHTML = `<h3>${esc(item.title)} <span class="badge open">${esc(item.status)}</span></h3><p class="formula">${esc(item.statement)}</p><p>${esc(item.notes)}</p>`;
      host.appendChild(article);
    });
  }
  async function init() {
    try {
      const [manifest, queue, curation, obligations, deployment] = await Promise.all([
        json('data/proof-atlas/manifest.json'), json('data/proof-atlas/work-queue.json', true),
        json('data/proof-atlas/curation-index.json', true), json('data/proof-atlas/open-obligations.json'),
        json('data/proof-atlas/deployment.json', true),
      ]);
      state.manifest = manifest; state.queue = queue;
      const curationItems = curation && Array.isArray(curation.items) ? curation.items : [];
      curationItems.forEach(record => {
        if (record && typeof record.id === 'string') state.curation.set(record.id, record);
      });
      renderMeta(deployment); renderDomains();
      renderOpen(Array.isArray(obligations.items) ? obligations.items : []);
      const domains = Object.keys(manifest.indexed.byDomain);
      const bundles = await Promise.all(domains.map(domain => json(`data/proof-atlas/domains/${encodeURIComponent(domain)}.json`)));
      bundles.forEach((bundle, index) => {
        const domain = domains[index];
        const items = bundle && Array.isArray(bundle.items) ? bundle.items : [];
        state.domains.set(domain, items);
        state.items.push(...items);
      });
      $('home-atlas-domain').onchange = event => { state.domain = event.target.value; applyFilters(); };
      $('home-atlas-status').onchange = event => { state.status = event.target.value; applyFilters(); };
      let debounce;
      $('home-atlas-search').oninput = event => {
        clearTimeout(debounce); debounce = setTimeout(() => { state.query = event.target.value; applyFilters(); }, 180);
      };
      $('home-atlas-prev').onclick = () => { state.page = Math.max(0, state.page - 1); renderResults(); };
      $('home-atlas-next').onclick = () => { state.page++; renderResults(); };
      document.addEventListener('keydown', event => {
        if (event.key === '/' && !/INPUT|TEXTAREA|SELECT/.test(document.activeElement.tagName)) {
          event.preventDefault(); $('home-atlas-search').focus();
        }
      });
      applyFilters();
    } catch (error) {
      $('home-atlas-error').textContent = `Proof Atlas konnte nicht geladen werden: ${error.message}`;
    }
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
