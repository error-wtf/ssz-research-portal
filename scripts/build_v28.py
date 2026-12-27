"""Generate the V28 report from a pinned proof checkout supplied as argument."""
from pathlib import Path
import html, markdown, re, subprocess, sys
from urllib.parse import urljoin
import portal_shell as shell

root = Path(__file__).resolve().parents[1]
sha = '921bebcc052935a4609d5b6721d049a4d4a4dde8'
folder = 'docs/ssz-v28/'
base = f'https://github.com/error-wtf/beweise/blob/{sha}/{folder}'

def read(name):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':'+folder+name], text=True)

source = re.sub(r'\]\(([^)]+)\)',lambda m:']('+urljoin(base,m[1])+')',read('README.md'))
body = markdown.markdown(source, extensions=['tables','fenced_code'])
blocks = re.findall(r"^SSZ\.V28\.(\w+) (.*?depends on axioms: [^\n]+)",read('lean.txt'),re.S|re.M)
if len(blocks)!=12 or sum('(hb : BddAbove' in t for _,t in blocks)!=7:
    raise ValueError('scope changed')
def group(cond):
    return ''.join(f'<details><summary>{name}</summary><pre>SSZ.V28.{name} {html.escape(t)}</pre></details>'
                   for name,t in blocks if ('(hb : BddAbove' in t)==cond)
(root/'ssz-v28.html').write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>SSZ V28 · Kritische Ladung und minimierende Folgen</title>
{shell.head_meta('', 'SSZ V28 beweist für die korrigierten M1-Profile ohne zusätzliche Annahmen: Unterhalb jeder festen Energiegrenze unter E⋆ bleibt die gewichtete Normgröße J für alle Ladungen gleichmäßig beschränkt; dazu Schwellenformel und Endpunktkriterium.')}
{shell.head_assets('')}
<link rel="stylesheet" href="assets/css/sektoren.css">
<style>.sektor table{{display:block;min-width:0;max-width:100%;overflow:auto}}.sektor td,.sektor th{{padding:.5rem;text-align:left;border-bottom:1px solid var(--line)}}.sektor summary{{cursor:pointer;padding:.6rem}}.sektor details{{border-bottom:1px solid var(--line)}}.sektor article{{max-width:90ch;margin:1rem auto}}</style></head>
<body>{shell.navigation('')}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div class="sektor"><article><p class="eyebrow"><a href="ssz-v27.html">Zurück zu V27</a> · <a href="ssz-v29.html">Weiter zu V29</a> · <a href="#lean28">12 Lean-Sätze</a></p>
{body}
<h2 id="lean28">Formale Aussagen und Axiome</h2>
<p>Öffne einen Satz, um seinen vollständigen Typ und die verwendeten Axiome zu sehen.</p>
<h3>5 Sätze ohne Defizitschranke</h3>{group(False)}
<h3>7 Sätze mit Defizitschranke</h3>{group(True)}
<p><a href="{base}README.md">Beweisstand {sha[:12]}</a></p></article></div></main>{shell.footer('')}</body></html>''')
