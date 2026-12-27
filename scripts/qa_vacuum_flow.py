import sys
from playwright.sync_api import sync_playwright
base=sys.argv[1]
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path='/usr/bin/chromium')
 p=b.new_page()
 errors=[]
 p.on('pageerror',lambda e: errors.append(str(e)))
 p.goto(base+'weak-field.html?flow=33', wait_until='domcontentloaded')
 for w in (390,1280):
  p.set_viewport_size(dict(width=w,height=810))
  assert p.evaluate("document.querySelector('#v33').scrollWidth<=innerWidth")
  for t,L in [(-20,2.712399654),(-30,2.712473922),(8,None)]:
   p.locator('#flow-t').fill(str(t))
   text=p.locator('#flow-values').inner_text()
   if L: assert abs(float(text.split(' = ')[-1])-L)<1e-7,text
  for x in ('0','0.05'):
   p.locator('#jet-w').fill(x)
   assert p.locator('#jet-values').inner_text().endswith(f'{3*float(x)**2:.6f}')
 print('V32 V33 ok',flush=True)
 p.goto(base+'proof-atlas.html?flow=33',wait_until='domcontentloaded')
 for dom,name in [('rh','gramMat'),('ssz-versions','barrier')]:
  p.select_option('#pa-domain',dom)
  p.fill('#pa-search',name)
  row=p.locator('tbody tr').filter(has=p.get_by_text(name,exact=True)).filter(has_text='KERNEL_AUDITED').first
  row.click(timeout=45000)
  p.wait_for_function("document.querySelector('#det-kstatus').innerText.includes('Quellhash')",timeout=30000)
  if name=='barrier':
   p.locator('#det-deps button').first.wait_for()
   assert 'slope' in p.locator('#det-deps').inner_text()
  print(name,p.locator('#det-deps').inner_text()[:100])
 assert not errors,errors
