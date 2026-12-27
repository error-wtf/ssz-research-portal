"""Check the critical branch plots locally or on Pages."""
from pathlib import Path
import sys
from playwright.sync_api import sync_playwright
base=sys.argv[1].rstrip('/')+'/'
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path='/usr/bin/chromium')
    p=browser.new_page()
    errors=[]
    p.on('pageerror',lambda e: errors.append(str(e)))
    for n in range(32,36):
        f=f'ssz-v{n}.html'
        response=p.goto(base+f+'?orbits=35', wait_until='domcontentloaded')
        assert response.ok and response.body()==Path(f).read_bytes(),f
        p.wait_for_function("document.querySelector('#values').textContent.length > 10")
        initial=p.locator('#values').inner_text()
        print(f,initial,flush=True)
        for width in [390,1280]:
            p.set_viewport_size(dict(width=width,height=820))
            assert p.evaluate('document.documentElement.scrollWidth <= innerWidth'),(f,width)
            for k in ('min','max'):
                p.locator('#position').evaluate("(s,k)=>{s.value=s[k];s.dispatchEvent(new Event('input'))}",k)
                values=p.locator('#values').inner_text()
                assert initial!=values and 'NaN' not in values and '∞' not in values
            p.click('#focus-point')
            assert p.locator('#values').inner_text()==initial
        assert p.locator('a[href^="proofs/field-"]').count()=={32:4,33:9}.get(n,0)
        if n>33:
            assert p.locator('a[href^="proofs/orbit-"]').count()=={34:7,35:4}[n]
            radius=float(initial.split('R/μ = ')[1].split(' ')[0].replace(',','.'))
            assert abs(radius-(2.367885 if n==34 else 5.895111))<.000003
    assert not errors,errors
