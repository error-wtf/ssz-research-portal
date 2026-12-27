import sys,json
from pathlib import Path
from playwright.sync_api import sync_playwright
base=sys.argv[1].rstrip("/")+"/"
wanted={str(f) for key in ['rotation','rapidity','ticks','clocks','budget','euler26','cayley','traversal','frequency','field','orbit'] for f in Path('proofs').glob(key+'-*.html')}
assert len(wanted)==328
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path='/usr/bin/chromium')
 p=b.new_page()
 errors=[]
 p.on('pageerror',lambda e: errors.append(str(e)))
 p.goto(base+'proofs.html',wait_until='domcontentloaded')
 p.wait_for_function("document.querySelectorAll('#pl-curated a').length>=707",timeout=60000)
 assert wanted<={l.split('#')[0] for l in p.locator('#pl-curated a').evaluate_all("els=>els.map(e=>e.getAttribute('href'))")}
 p.goto(base+'proof-atlas.html',wait_until='domcontentloaded')
 p.wait_for_function("document.querySelectorAll('#pl-select option').length>=707",timeout=180000)
 seen=p.evaluate(r"""() => {
 const q=id=>document.getElementById(id), select=q('pl-select'), out=[];
 for (let i=0;i<select.options.length;i++){
 select.selectedIndex=i;select.dispatchEvent(new Event('change'));
 const path=q('pl-file').getAttribute('href').split('#')[0];
 if (!/^proofs\/(ticks|rotation|rapidity|clocks|budget|euler26|cayley|traversal|frequency|field|orbit)-/.test(path)) continue;
 const first=q('pl-math').textContent;
 q('pl-next').click();
 if(first!==q('pl-math').textContent && q('pl-status').textContent.includes('INTERNE ZWEITPRÜFUNG')) out.push(path);
 }
 return out;
 }""")
 assert wanted==set(seen) and not errors,(wanted-set(seen),errors)
 print(len(seen),'atlas interactions passed')
