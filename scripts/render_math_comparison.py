"""Render the pinned comparison from a clean beweise commit with Python-Markdown tables."""
from pathlib import Path
import subprocess, sys, re, markdown

repo = Path(sys.argv[1])
commit = subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
source = subprocess.check_output(['git','-C',repo,'show','HEAD:OPENAI_MATH_COMPARISON.md'],text=True)
url = f'https://github.com/error-wtf/beweise/blob/{commit}/OPENAI_MATH_COMPARISON.md'
source = source.replace('docs/rh-green-v11-b10/PROVENANCE_GALLERY.md','provenance.html#gespraechsrueckblick')
source = source.replace(chr(92)+'|','∣')
# Protect math from Markdown emphasis and underscore parsing.
math = []
def reserve(m):
    math.append(m[0])
    return f'FORMULABLOCK{len(math)}END'
body = markdown.markdown(re.sub(r'\$\$.*?\$\$|\$[^$\n]+\$',reserve,source,flags=re.S),extensions=['tables'])
for n,formula in enumerate(math,1):
    body = body.replace(f'FORMULABLOCK{n}END',r'\['+formula[2:-2]+r'\]' if formula.startswith('$$') else r'\('+formula[1:-1]+r'\)')
body = body.replace('<table>', '<div class="prov-table-wrap" tabindex="0"><table class="prov-table">').replace('</table>', '</table></div>')
template = Path('provenance.html').read_text()
head = template.split('<main id="main"')[0].replace('aria-current="page" ','')
head = re.sub('<title>.*?</title>','<title>PTATG and openai/math · Dates, formulas and provenance</title>',head)
head = re.sub('<meta name="description".*?>','<meta name="description" content="PTATG and openai/math compared with a source-by-source timeline and a two-prime tensor example.">',head)
head = head.replace('</head>','''<style>main {overflow-wrap:anywhere} main h1 {font-size:clamp(1.7rem,4vw,3rem)} main h2 {margin-top:2rem} .prov-table {min-width:44rem} mjx-container[display] {overflow:auto;max-width:100%}</style>
<script defer src="assets/js/mathjax-config.js?v=20260803.5"></script>
<script defer src="assets/vendor/mathjax/tex-svg.js"></script></head>''')
Path('openai-math-comparison.html').write_text(head+f'''<main id="main" class="page"><article class="section">
<nav class="actions"><a class="button" href="provenance.html#gespraechsrueckblick">Screenshots 4–6</a><a class="button" href="{url}">Source · {commit[:7]}</a></nav>
{body}
</article></main>
<footer'''+template.split('<footer',1)[1])
