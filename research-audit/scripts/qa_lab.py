from playwright.sync_api import sync_playwright
from pathlib import Path
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path='/usr/bin/chromium')
 for width in [375,1280]:
  p=b.new_page(viewport=dict(width=width,height=950))
  errors=[]
  p.on('pageerror',lambda e: errors.append(str(e)))
  p.goto(Path('../assets/media/ssz-audit.html').resolve().as_uri())
  p.locator("#theme").click()
  for i in range(5):
   p.locator('nav button').nth(i).click()
   for select in p.locator('select').all():
    for j in range(select.locator('option').count()):select.select_option(index=j)
   for slider in p.locator('input').all():
    for k in ['Home','End']:slider.press(k)
   a=p.locator('article').inner_text()
   print(width,i,a[:35])
   assert not errors and a and not any(q in a for q in ['undefined','NaN','Infinity']),errors
   assert p.evaluate('document.documentElement.scrollWidth <= innerWidth')
  p.close()
 b.close()
