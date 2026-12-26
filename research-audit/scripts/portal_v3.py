from pathlib import Path
import json,os,subprocess
from bs4 import BeautifulSoup
from playwright.sync_api import sync_playwright
wd=Path(os.environ['WD'])
pages={}
for name in ['qa'+str(i) for i in range(6)]+['atlasfinal','rhfinal']:
 d=json.loads((wd/name/'report.json').read_text())
 assert d['ok'] and not any(d[k] for k in ['consoleErrors','pageErrors','responseErrors']),(name,d['pageErrors'])
 for p in d['pages']:pages[p['path']]=p
assert len(pages)==77
for p in pages:
 soup=BeautifulSoup((Path('..')/p).read_text(),'html.parser')
 assert soup.find('meta',attrs={'name':'description'}).get('content'),p
orig=subprocess.check_output(['git','-C','..','show','HEAD:rh-proof-candidate.html'])
assert orig.split(b'<!-- RH_MANUSCRIPT_START -->')[1]==Path('../rh-proof-candidate.html').read_bytes().split(b'<!-- RH_MANUSCRIPT_START -->')[1]
print(len(pages),sum(len(p['checks']) for p in pages.values()),'no browser errors, all meta descriptions, original manuscript preserved')
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path='/usr/bin/chromium')
 page=b.new_page()
 failures=[]
 page.on('pageerror',lambda e:failures.append(str(e)))
 page.on('console',lambda m:failures.append(m.text) if m.type=='error' else None)
 base='http://127.0.0.1:18743/'
 page.goto(base+'atlas.html')
 page.wait_for_selector('.atlas-card')
 cards=page.locator('.atlas-card')
 assert cards.count()==44
 domains=page.locator('#atlas-domain option').count()
 total=0
 for i in range(1,domains):
  page.locator('#atlas-domain').select_option(index=i)
  total+=cards.count()
 assert total==44
 print(domains-1,'domains',total,'cards')
 page.goto(base+'rh-proof-candidate.html')
 page.locator('[data-derivation="4"]').click()
 assert 'positive energies' in page.locator('[data-derivation-title]').inner_text()
 page.locator('a[href*="ssz-audit.html"]').first.click()
 page.wait_for_selector('article strong')
 assert 'E₋' in page.locator('article').inner_text()
 page.locator('nav button').last.click()
 assert 'Nullprognose' in page.locator('article').inner_text()
 assert not failures,failures
 print('RH -> Green -> empirical lab OK')
 b.close()
Path('reports/portal_v3.json').write_text(json.dumps(dict(pageCount=len(pages),checks=sum(len(p['checks']) for p in pages.values()),errors=0,domains=domains-1,results=list(pages.values())),ensure_ascii=False))
