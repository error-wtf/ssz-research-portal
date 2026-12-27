"""Generate the V30 report from a pinned proof checkout supplied as argument."""
from pathlib import Path
import html, markdown, re, subprocess, sys
from urllib.parse import urljoin
import portal_shell as shell

root = Path(__file__).resolve().parents[1]
sha = 'd776ffdc53efe1bc1d872f8b33b7c8cf15d04ec0'
folder = 'docs/ssz-v30/'
base = f'https://github.com/error-wtf/beweise/blob/{sha}/{folder}'

def read(name):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':'+folder+name], text=True)

source = re.sub(r'\]\(([^)]+)\)',lambda m:']('+urljoin(base,m[1])+')',read('README.md'))
body = markdown.markdown(source, extensions=['tables','fenced_code'])
blocks = re.findall(r"^SSZ\.V30\.(\w+) (.*?depends on axioms: [^\n]+)",read('lean.txt'),re.S|re.M)
if len(blocks)!=10:
    raise ValueError('scope changed')
def group():
    return ''.join(f'<details><summary>{name}</summary><pre>SSZ.V30.{name} {html.escape(t)}</pre></details>'
                   for name,t in blocks)
(root/'ssz-v30.html').write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>SSZ V30 · Lokale Masse und gewichtete Konzentration</title>
{shell.head_meta('', 'SSZ V30 beweist für das korrigierte M1-Modell eine räumliche Aussage über alle zulässigen Profile unter einer festen Energiegrenze: gewichtete Konzentration und lokale Masse. Die Beweise verwenden die Schwelle aus V28 und die Definitionen des M1-Funktionals.')}
{shell.head_assets('')}
<link rel="stylesheet" href="assets/css/sektoren.css">
<style>.sektor table{{display:block;min-width:0;max-width:100%;overflow:auto}}.sektor td,.sektor th{{padding:.5rem;text-align:left;border-bottom:1px solid var(--line)}}.sektor summary{{cursor:pointer;padding:.6rem}}.sektor details{{border-bottom:1px solid var(--line)}}.sektor article{{max-width:90ch;margin:1rem auto}}</style>
</head>
<body>{shell.navigation('')}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div class="sektor"><article><p class="eyebrow"><a href="ssz-v29.html">Zurück zu V29</a> · <a href="ssz-v31.html">Weiter zu V31</a> · <a href="#lean30">10 Lean-Sätze</a></p>
<p><a href="https://raw.githubusercontent.com/error-wtf/beweise/{sha}/docs/pdf/nachweise/ssz-v30-lokale-masse.pdf">Bericht als PDF</a></p>
{body}
<h2 id="lean30">Formale Aussagen und Axiome</h2>
<p>Öffne einen Satz, um seinen vollständigen Typ und die verwendeten Axiome zu sehen.</p>
{group()}
<p><a href="{base}README.md">Beweisstand {sha[:12]}</a></p></article></div></main>{shell.footer('')}</body></html>''')
