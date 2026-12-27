"""Playwright checks for the landing page against the deployed atlas."""
from playwright.sync_api import sync_playwright
import sys
with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path='/usr/bin/chromium')
    p = browser.new_page()
    errors = []
    p.on('pageerror', lambda e: errors.append(str(e)))
    base = sys.argv[1].rstrip('/')+'/'
    manifest = p.request.get(base+'data/proof-atlas/manifest.json').json()
    p.goto(base+'index.html', wait_until='domcontentloaded')
    p.wait_for_function(r"""count => Number(document.querySelector('#home-atlas-deps')
        .innerText.replace(/\D/g,''))===count""", arg=manifest['indexed']['dependencyEdges'])
    assert p.locator('.metric-sheet tbody tr').count()==4
    assert p.locator('.metric-sheet tbody strong').all_text_contents()==['50 %','100 %']
    assert p.locator('.metric-sheet tbody th').nth(1).inner_text()=='PPN γ'
    for width in [1440,390,320,768,1024]:
        p.set_viewport_size(dict(width=width,height=1050))
        assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'),width
        assert p.locator('.metric-sheet').evaluate('el=>el.scrollWidth<=el.clientWidth'),width
    for n in range(32,36):
        p.locator(f'.research-path a[href="ssz-v{n}.html"]').click()
        p.wait_for_selector('#values:not(:empty)')
        print(n,p.locator('#values').inner_text())
        p.go_back(wait_until='domcontentloaded')
    p.fill('#home-atlas-search','unique_on_branch')
    p.locator('.home-atlas-result').filter(has_text='unique_on_branch').first.click()
    p.locator('#home-atlas-detail-deps a').filter(has_text='SSZ.V35.isco_exists_unique').click()
    p.wait_for_url('**/proof-atlas.html#*')
    assert not errors,errors
    print('Home comparison, five widths, research links and kernel navigation passed')
