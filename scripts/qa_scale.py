"""Public navigation, complete comparison and conditional energy bound."""
from playwright.sync_api import sync_playwright
import sys
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path='/usr/bin/chromium')
    for width in (320,390,1280):
        p=browser.new_page(viewport=dict(width=width,height=920))
        p.set_default_timeout(12000)
        p.goto(sys.argv[1]+'index.html?review=b14',wait_until='domcontentloaded')
        p.locator('a[href="openai-math-comparison.html"]').first.click()
        p.wait_for_selector('mjx-container[display]')
        assert p.locator('main table').count()==3
        assert p.locator('mjx-merror').count()==0
        assert '51 and 69 days' in p.inner_text('main')
        assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'), ('comparison',width)
        p.locator('main a[href*="gespraechsrueckblick"]').first.click()
        assert p.locator('main img').count()>=6
        p.goto(sys.argv[1]+'ptatg-scale.html',wait_until='domcontentloaded')
        assert p.locator('tbody tr').count()==10
        for n in ('0.15','0.25','0.36'):
            p.fill('#eta',n)
            assert ('No finite' in p.inner_text('#bound'))==(float(n)>=.25)
        assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'),('scale',width)
        print(width,'OK')
        p.close()
