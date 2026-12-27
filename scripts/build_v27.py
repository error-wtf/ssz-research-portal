"""python scripts/build_v27.py /path/to/beweise"""
from pathlib import Path
import subprocess, sys, re, markdown, html
from urllib.parse import urljoin
import portal_shell as shell

root = Path(__file__).resolve().parents[1]
sha = 'fb54f429f57e809809811e8980fd23610dacd4de'
folder = 'docs/ssz-v27/'
base = f'https://github.com/error-wtf/beweise/blob/{sha}/{folder}'

def read(name):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':'+folder+name], text=True)

def section(key, name):
    s = re.sub(r'\]\(([^)]+)\)',lambda m:']('+urljoin(base,m[1])+')',read(name+'.md'))
    if key != 'modell':
        s = re.sub('^#', '##', s, flags=re.M)
    return f'<section id="{key}">'+markdown.markdown(s, extensions=['tables','fenced_code'])+'</section>'

body = section('modell','README') + section('plateau','PLATEAU') + section('metrik','METRIK') + section('pruefung','REVIEW')
(root/'ssz-v27.html').write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>SSZ V27 · Gerichtete Geometrie, Bindung und Plateau</title>
{shell.head_meta('', 'SSZ V27 trennt die Modellversionen, legt einen analytischen Plateau-Beweisentwurf vor und prüft die Konsequenzen der festgelegten Metrik: Prüfbericht und 34 geprüfte Lean-Typen mit Axiomen, ohne empirische Bestätigung.')}
{shell.head_assets('')}
<link rel="stylesheet" href="assets/css/sektoren.css">
<style>.sektor table{{display:block;min-width:0;max-width:100%;overflow:auto}}.sektor td,.sektor th{{padding:.5rem;text-align:left;border-bottom:1px solid var(--line)}}.sektor section{{scroll-margin-top:7rem}}.sektor summary{{cursor:pointer}}.sektor input{{width:100%}}.sektor output{{font-variant-numeric:tabular-nums}}</style>
<script defer src="assets/js/v27.js"></script></head><body>
{shell.navigation('')}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div class="sektor"><p class="eyebrow">Forschungsbericht · SSZ V27</p>
<nav aria-label="Kapitel"><a href="ssz-v28.html">Neu · V28 zur kritischen Ladung</a> · <a href="#modell">Modellvergleich</a> · <a href="#plateau">Plateau</a> · <a href="#metrik">Metrik und Bahnen</a> · <a href="#pruefung">Nachweise</a></nav>
{body}
<section><h2>Welche Kreisbahnen sind möglich?</h2>
<p>Der farbige Streifen zeigt die beiden stabilen Bereiche, die Lücke zwischen den Photonenringen und den schmalen instabilen Bereich am äußeren Rand.</p>
<svg viewBox="0 0 600 65" role="img" aria-label="Radien von 1,8 bis 2,2. Grün stabil, Grau keine zeitartige Kreisbahn, Orange instabil.">
<rect y="8" width="600" height="22" fill="#33ad91"/><rect x="127.3275" y="8" width="368.482" height="22" fill="#8593a6"/><rect x="495.8095" y="8" width="103.991" height="22" fill="#ed9349"/>
<g fill="currentColor" font-size="16"><text y="54">1,8</text><text x="127" y="54" text-anchor="middle">1,8849</text><text x="496" y="54" text-anchor="middle">2,1305</text><text x="600" y="54" text-anchor="end">2,2</text></g>
<path id="cursor27" stroke="currentColor" stroke-width="3" d="M300 0v36"/></svg>
<label for="radius27">Radius x in Schwarzschildradien</label>
<input id="radius27" type="range" min="1.8" max="2.2" step="0.00001" value="2">
<output for="radius27" id="orbit27">2,00000 · Keine zeitartige Kreisbahn</output>
<p>Die Einteilung nutzt die gerundeten Intervallgrenzen der Tabelle. Der äußerste stabile Abschnitt ist hier schmaler als ein Pixel bei 600 Pixel Bildbreite.</p></section>
<section><h2>Formale Nachweise</h2><a href="{base}README.md">Beweisstand {sha[:12]}</a>
<details><summary>34 Sätze und die bedingte Äquivalenz für T09</summary><pre>{html.escape(read('lean.txt'))}</pre></details>
<details><summary>Transitive Quellen im Projekt</summary><pre>{html.escape(read('SOURCES.txt'))}</pre></details></section>
</div></main>{shell.footer('')}</body></html>''')
