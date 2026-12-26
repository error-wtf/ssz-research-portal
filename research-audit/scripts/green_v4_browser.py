from playwright.sync_api import sync_playwright
from pathlib import Path
import sys
base=sys.argv[1]
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path='/usr/bin/chromium')
 p=b.new_page()
 p.set_default_timeout(12000)
 errors=[]
 p.on('pageerror',lambda e: errors.append(str(e)))
 p.on('console',lambda m:errors.append(m.text[:90]) if m.type=='error' else None)
 def visit(path):
  resp=p.goto(base+path,wait_until='domcontentloaded')
  assert resp.ok,(path,resp.status)
 visit('green-v4.html')
 links=p.locator('.g-list a').evaluate_all("els=>els.map(e=>e.getAttribute('href'))")
 assert len(links)==18
 for i in range(18):
  p.select_option('#g-select',index=i)
  p.wait_for_function('url=>document.getElementById("g-go").getAttribute("href")===url',arg=links[i])
  assert p.locator('output').inner_text()
 for j,path in enumerate(links+['green-v4.html']):
  visit(path)
  assert p.locator('.nav-links a').count()>20
  for width in [390,1300]:
   p.set_viewport_size(dict(width=width,height=890))
   p.locator('[data-theme-toggle]').first.evaluate('el=>el.click()')
   for slider in p.locator('.g-plot input').all():
    for k in ['Home','End']:
     slider.press(k)
     val=p.locator('output').inner_text()
     assert val and 'NaN' not in val and 'Infinity' not in val,(path,val)
   if p.evaluate('document.documentElement.scrollWidth>innerWidth+2'):print('overflow',path,width)
  print('ok',path,flush=True)
 for name in ['proofs','proof-atlas','reproducibility','evidence','visual-lab','rh-proof-candidate']:
  visit(name+'.html')
  assert p.locator('main a[href="green-v4.html"]').count()
 print('integration OK',errors[:6])
 assert not errors
 b.close()
