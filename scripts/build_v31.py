"""Generate the V31 report from a pinned proof checkout supplied as argument."""
from pathlib import Path
import html, markdown, re, subprocess, sys
from urllib.parse import urljoin
import portal_shell as shell

root = Path(__file__).resolve().parents[1]
sha = 'f3427916a17cc541a0bb89037889f30b544459da'
folder = 'docs/ssz-v31/'
base = f'https://github.com/error-wtf/beweise/blob/{sha}/{folder}'

def read(name):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':'+folder+name], text=True)

chapters = {'README':'Plateauenergie und gravitativer Grenzzustand',
            'KAPAZITAET':'Kapazität', 'INTERVALL':'Energieintervall',
            'VIRIAL':'Virial und Fluss', 'FERNFELD':'Fernfeld'}
descriptions = {
    'README': 'SSZ V31: In Lean bewiesen ist die universelle Skalierung E⋆=(ℓ/G)𝒦 für alle Parametersätze des korrigierten M1-Modells, dazu exakte Plateau-Charakterisierung, radiale Energieschranke und konditionales Fernfeld; 52 Sätze mit Typen und Axiomen.',
    'KAPAZITAET': 'SSZ V31, Kapitel Kapazität: Recovery-Werte, kleinster Recovery-Wert als Plateauenergie und Übertragung zwischen Parametersätzen sind in Lean bewiesen; der Übergang zum radialen Minimum ist analytischer Entwurf.',
    'INTERVALL': 'SSZ V31, Kapitel Energieintervall: Für jedes zulässige Radialfeld gilt die untere Schranke (ℓ/G)·4/(3√3·e); eine obere Vergleichsrechnung nutzt das exakte Außenintegral 24−65/e.',
    'VIRIAL': 'SSZ V31, Kapitel Virial und Fluss: Dilatation schwacher M1-Felder, Virialsatz W₂=W₄ am Skalenminimum, Flussidentität und Ursprungsspur; die klassische Feldgleichung bleibt Voraussetzung.',
    'FERNFELD': 'SSZ V31, Kapitel Fernfeld: Explizite Restabschätzungen und die konditionale Entwicklung y(r)=−GE/r+O(r⁻⁵) aus angegebenen Feldhypothesen; ohne kovariante Dynamik oder empirische Bestätigung.',
}
def page(name):
    return 'ssz-v31' + ('' if name == 'README' else '-'+name.lower()) + '.html'

def resolve(m):
    key = m[1].removesuffix('.md')
    return ']('+(page(key) if key in chapters else urljoin(base,m[1]))+')'

blocks = re.findall(r"^SSZ\.V31\.([\w.]+) (.*?depends on axioms: [^\n]+)",read('lean.txt'),re.S|re.M)
if len(blocks)!=52 or len(set(k for k,t in blocks))!=52:
    raise ValueError('scope changed')
proofs = ''.join(f'<details><summary>{name}</summary><pre>SSZ.V31.{name} {html.escape(t)}</pre></details>'
                 for name,t in blocks)
for key,title in chapters.items():
    source = re.sub(r'\]\(([^)]+)\)',resolve,read(key+'.md'))
    body = markdown.markdown(source,extensions=['tables','fenced_code'])
    nav = ' · '.join(f'<a href="{page(k)}">{label if k!="README" else "Übersicht"}</a>'
                     if k!=key else f'<strong>{label if k!="README" else "Übersicht"}</strong>'
                     for k,label in chapters.items())
    if key=='README':
        body += '<h2 id="lean31">52 Lean-Sätze und Axiome</h2><p>Öffne einen Namen für den vollständigen Typ mit allen Voraussetzungen.</p>'+proofs
    else:
        pdf = f'https://raw.githubusercontent.com/error-wtf/beweise/{sha}/docs/pdf/nachweise/ssz-v31-{key.lower()}.pdf'
        body += f'<p><a class="button" href="{pdf}">Kapitel als PDF</a></p>'
    (root/page(key)).write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>SSZ V31 · {title}</title>{shell.head_meta('', descriptions[key])}{shell.head_assets('')}
<link rel="stylesheet" href="assets/css/sektoren.css">
<style>.sektor table{{display:block;min-width:0;max-width:100%;overflow:auto}}.sektor td,.sektor th{{padding:.5rem;text-align:left;border-bottom:1px solid var(--line)}}.sektor summary{{cursor:pointer;padding:.6rem}}.sektor details{{border-bottom:1px solid var(--line)}}.sektor article{{max-width:90ch;margin:1rem auto}}.sektor nav{{line-height:2;margin:1rem 0}}</style></head>
<body>{shell.navigation('')}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div class="sektor"><article><p class="eyebrow">SSZ V31 · <a href="ssz-v30.html">V30</a> · <a href="ssz-v31.html#lean31">52 Lean-Sätze</a></p>
<nav aria-label="Kapitel">{nav}</nav>{body}
<p>Carmen Casu und Lino Casu · KI-Assistenz · <a href="{base}README.md">Beweisstand {sha[:12]}</a></p>
</article></div></main>{shell.footer('')}</body></html>''')
