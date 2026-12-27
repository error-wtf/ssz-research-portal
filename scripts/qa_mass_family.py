"""Cross-check all cases against the independently archived V36 results."""
from pathlib import Path
import csv
import sys
from playwright.sync_api import sync_playwright

with Path(sys.argv[2]).open() as source:
    cases = list(csv.reader(source, skipinitialspace=True))[1:]
with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path='/usr/bin/chromium')
    p = browser.new_page()
    errors = []
    p.on('pageerror', lambda e: errors.append(str(e)))
    p.goto(sys.argv[1].rstrip('/')+'/ssz-v36.html', wait_until='domcontentloaded')
    for width in [320,390,1280]:
        p.set_viewport_size(dict(width=width,height=950))
        for i, row in enumerate(cases):
            p.select_option('#case',str(i))
            text = p.inner_text('#values')
            assert all(x in text for x in row[1:] if x != 'not found'), (i,text)
            assert p.locator('meter').count()==sum(row[j]!='not found' for j in (1,3))
            assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'),width
        print(width,len(cases),'OK')
    assert not errors,errors
