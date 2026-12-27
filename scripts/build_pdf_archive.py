"""Generate the searchable catalog from a pinned beweise checkout (argv[1])."""
from pathlib import Path
from html import escape
import json, subprocess, sys
import portal_shell as shell

root = Path(__file__).resolve().parents[1]
sha = 'f3427916a17cc541a0bb89037889f30b544459da'
base = f'https://github.com/error-wtf/beweise/blob/{sha}/docs/pdf/'
raw = f'https://raw.githubusercontent.com/error-wtf/beweise/{sha}/docs/pdf/'
rows = json.loads(subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':docs/pdf/katalog.json']))
groups = {'nachweise':'Prüfberichte zu SSZ und RH','manuskripte':'Gesamtmanuskripte und Synthesen',
          'phasen':'Gerichtete Zeiten und Phasengeometrie','metrik':'Metrik und Dynamik',
          'grundlagen':'Grundlagen und Anwendungen'}
parts = []
for key,label in groups.items():
    items = []
    for r in rows:
        if not r['file'].startswith(key+'/'):
            continue
        path = escape(r['file'])
        note = ' · Kontakt entfernt' if r['contact_removed'] else ''
        items.append(f'''<li><div><a href="{raw}{path}">{escape(r['title'])}</a>
<small>{r['pages']} {'Seite' if r['pages']==1 else 'Seiten'}{note}</small></div>
<details><summary>Prüfsumme</summary><code>{r['sha256']}</code>
<a href="{base}{path}">GitHub</a></details></li>''')
    parts.append(f'<section data-group="{key}"><h2>{label}</h2><ul>{"".join(items)}</ul></section>')
options = ''.join(f'<option value="{key}">{label}</option>' for key,label in groups.items())
(root/'forschungsarchiv.html').write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Forschungsarchiv · SSZ und RH</title>{shell.head_meta('', 'Durchsuchbares Verzeichnis der öffentlichen SSZ- und RH-Prüfberichte als PDF mit Prüfsummen und Quelltext-Links auf einen festen beweise-Commit; ältere Manuskripte enthalten auch später korrigierte oder widerlegte Aussagen.')}{shell.head_assets('')}
<link rel="stylesheet" href="assets/css/sektoren.css">
<style>
#archiv [hidden]{{display:none}}#archiv ul{{list-style:none;padding:0}}#archiv li{{display:flex;flex-wrap:wrap;gap:.5rem;justify-content:space-between;padding:1rem 0;border-top:1px solid var(--line)}}#archiv small{{display:block;margin-top:.3rem}}#archiv summary{{cursor:pointer}}#archiv code{{display:block;max-width:34ch;white-space:normal;overflow-wrap:anywhere}}
#archiv input,#archiv select{{padding:.75rem;max-width:100%;border-radius:.5rem;background:var(--surface);color:var(--text);border:1px solid var(--line);font:inherit;width:100%}}#archiv form{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,17rem),1fr));gap:1rem}}
</style><script defer src="assets/js/pdf-archive.js"></script></head><body>{shell.navigation('')}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div id="archiv" class="sektor"><p class="eyebrow">SSZ und RH · {len(rows)} PDFs · {sum(r['pages'] for r in rows):,} Seiten</p>
<h1>Forschungsarchiv</h1>
<p>Die Titel öffnen die PDF-Dateien direkt. Ältere Manuskripte enthalten auch später korrigierte oder widerlegte Aussagen. Die formalen Ergebnisse und ihre Voraussetzungen findest du in <a href="ssz-v31.html">V31</a>, <a href="ssz-v30.html">V30</a>, <a href="ssz-v29.html">V29</a>, <a href="ssz-v28.html">V28</a>, <a href="ssz-v27.html">V27</a> und im <a href="sektoren.html">RH-Labor</a>.</p>
<p><a href="{base}README.md">Quellen und Rechte</a> · <a href="{raw}katalog.json">Katalog als JSON</a></p>
<form role="search"><label>Titel oder Prüfsumme<input id="pdf-query" type="search" placeholder="z. B. V28, Sagnac, RH"></label>
<label>Thema<select id="pdf-group"><option value="">Alle Themen</option>{options}</select></label></form>
<p id="pdf-count" aria-live="polite">{len(rows)} Dokumente</p>
{''.join(parts)}</div></main>{shell.footer('')}</body></html>'''.replace('1,514 Seiten','1.514 Seiten'))
