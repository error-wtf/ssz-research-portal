"""Generate the V29 report from a pinned proof checkout supplied as argument."""
from pathlib import Path
import html, markdown, re, subprocess, sys
from urllib.parse import urljoin
import portal_shell as shell

root = Path(__file__).resolve().parents[1]
sha = '7101dddbd979778bbfe76b98af3494209c615122'
folder = 'docs/ssz-v29/'
base = f'https://github.com/error-wtf/beweise/blob/{sha}/{folder}'

def read(name):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':'+folder+name], text=True)

source = re.sub(r'\]\(([^)]+)\)',lambda m:']('+urljoin(base,m[1])+')',read('README.md'))
body = markdown.markdown(source, extensions=['tables','fenced_code'])
blocks = re.findall(r"^SSZ\.V29\.(\w+) (.*?depends on axioms: [^\n]+)",read('lean.txt'),re.S|re.M)
if len(blocks)!=15 or sum('(hi : SSZ.V29.IntegralControl' in t for _,t in blocks)!=5:
    raise ValueError('scope changed')
def group(cond):
    return ''.join(f'<details><summary>{name}</summary><pre>SSZ.V29.{name} {html.escape(t)}</pre></details>'
                   for name,t in blocks if ('(hi : SSZ.V29.IntegralControl' in t)==cond)
(root/'ssz-v29.html').write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>SSZ V29 · Potenzprofil und Hardy-Schranke</title>
{shell.head_meta('', 'SSZ V29 bestimmt die optimale Potenz des quartischen Kostenfaktors zu 2/3, verschärft die Hardy-Schranke des Vergleichsfelds und leitet eine bedingte Ladungsschranke ab. Der Beweis von T09 bleibt offen.')}
{shell.head_assets('')}
<link rel="stylesheet" href="assets/css/sektoren.css">
<style>.sektor table{{display:block;min-width:0;max-width:100%;overflow:auto}}.sektor td,.sektor th{{padding:.5rem;text-align:left;border-bottom:1px solid var(--line)}}.sektor summary{{cursor:pointer;padding:.6rem}}.sektor details{{border-bottom:1px solid var(--line)}}.sektor article{{max-width:90ch;margin:1rem auto}}</style>
<script defer src="assets/js/v29.js"></script></head>
<body>{shell.navigation('')}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div class="sektor"><article><p class="eyebrow"><a href="ssz-v28.html">Zurück zu V28</a> · <a href="ssz-v30.html">Weiter zu V30</a> · <a href="#lean29">15 Lean-Sätze</a></p>
<p><a href="https://raw.githubusercontent.com/error-wtf/beweise/{sha}/docs/pdf/nachweise/ssz-v29-potenzprofil.pdf">Bericht als PDF</a> · <a href="#profil">Potenzprofil ausprobieren</a></p>
{body}
<section id="profil"><h2>Wie verändert der Exponent die Kosten?</h2>
<p>Der Regler zeigt die Faktoren der beiden radialen Integrale. Bei 2/3 ist der quartische Faktor minimal. Der quadratische Faktor wächst weiter mit a.</p>
<label for="power29">Exponent a in Schritten von 1/300</label>
<input id="power29" style="width:100%" type="range" min="151" max="450" value="200">
<output id="cost29" for="power29">a = 2/3 · quadratisch 4/9 · quartisch 16/27</output>
<p><button class="button" type="button" id="opt29">Minimum bei 2/3</button> <button class="button" type="button" id="old29">V27 bei 1</button></p></section>
<h2 id="lean29">Formale Aussagen und Axiome</h2>
<p>Öffne einen Satz, um seinen vollständigen Typ und die verwendeten Axiome zu sehen.</p>
<h3>10 Sätze ohne IntegralControl</h3>{group(False)}
<h3>5 Sätze mit IntegralControl</h3>{group(True)}
<p><a href="{base}README.md">Beweisstand {sha[:12]}</a></p></article></div></main>{shell.footer('')}</body></html>''')
