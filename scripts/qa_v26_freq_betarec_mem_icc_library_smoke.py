#!/usr/bin/env python3
"""Targeted public library-to-page smoke for betarec_mem_Icc.

Usage: python3 scripts/qa_v26_freq_betarec_mem_icc_library_smoke.py OUT_DIR [EXPECTED_PORTAL_COMMIT]
The report records the actually served deployment metadata and all browser interactions.
"""
from pathlib import Path
from datetime import datetime, timezone
from playwright.sync_api import sync_playwright
import hashlib
import json
import sys
import urllib.request

base = 'https://error-wtf.github.io/ssz-research-portal'
out = Path(sys.argv[1])
expected_commit = sys.argv[2] if len(sys.argv) > 2 else None
out.mkdir(parents=True, exist_ok=True)
with urllib.request.urlopen(base + '/data/proof-atlas/deployment.json', timeout=45) as response:
    deployment = json.loads(response.read())
report = {
    'base': base,
    'deployment': deployment,
    'expectedPortalCommit': expected_commit,
    'checkedAt': datetime.now(timezone.utc).isoformat(),
    'checks': [], 'consoleErrors': [], 'pageErrors': [], 'responseErrors': [],
}

def check(name, ok, detail=''):
    report['checks'].append({'name': name, 'ok': bool(ok), 'detail': str(detail)[:400]})
    print(('PASS ' if ok else 'FAIL ') + name + ((' ' + str(detail)) if not ok else ''))

def wire(page, label):
    page.on('console', lambda m: report['consoleErrors'].append(f'{label}: {m.text}') if m.type == 'error' else None)
    page.on('pageerror', lambda e: report['pageErrors'].append(f'{label}: {e}'))
    page.on('response', lambda r: report['responseErrors'].append(f'{label}: {r.status} {r.url}') if r.status >= 400 else None)

with sync_playwright() as p:
    browser = p.chromium.launch(executable_path='/usr/bin/chromium', headless=True, args=['--no-sandbox'])
    page = browser.new_page(viewport={'width': 1440, 'height': 1000})
    wire(page, 'desktop')
    page.goto(base + '/proofs.html', wait_until='domcontentloaded', timeout=60000)
    page.wait_for_function("document.querySelectorAll('#pl-results tr').length > 0", timeout=90000)
    norm = lambda s: page.locator(s).inner_text().replace('.', '').replace(' ', '')
    check('library indexed declarations 6909', norm('#pl-stat-indexed') == '6909', page.locator('#pl-stat-indexed').inner_text())
    check('library Lean files 766', norm('#pl-stat-files') == '766', page.locator('#pl-stat-files').inner_text())
    page.select_option('#pl-curation', 'curated')
    page.wait_for_function("document.querySelectorAll('#pl-results tr').length === 40", timeout=30000)
    check('curated filter shows 40 records', page.locator('#pl-results tr').count() == 40)
    row = page.locator('#pl-results tr').filter(has_text='betaRec_mem_Icc')
    check('betaRec_mem_Icc row present', row.count() == 1, row.count())
    link = row.locator("a[href*='ssz-v26-freq-betarec-mem-icc.html']")
    check('individual link present', link.count() >= 1, link.count())
    href = link.first.get_attribute('href')
    check('individual link includes theorem fragment', href and href.endswith('#theorem-detail'), href)
    link.first.click()
    page.wait_for_load_state('domcontentloaded')
    check('individual page navigation', page.url == base + '/proofs/ssz-v26-freq-betarec-mem-icc.html#theorem-detail', page.url)
    check('theorem heading', page.locator('#theorem-detail h1 code').inner_text() == 'SSZ.V26.Freq.betaRec_mem_Icc', page.locator('#theorem-detail h1 code').inner_text())
    page.click('[data-preset="2"]')
    text = page.inner_text('#calc')
    check('preset u=4 exact Ioo/Icc values', 'exakt: β=3/5, β+1=8/5, 1−β=2/5, Ioo=true, Icc=true' in text, text)
    page.locator('#f0').fill('6.5')
    page.locator('#f0').dispatch_event('input')
    text = page.inner_text('#calc')
    check('frequency slider changes frequencies', 'f₀=6.50 Hz' in text and 'f₊=13.000000000' in text and 'f₋=3.250000000' in text, text)
    check('frequency slider preserves exact beta', 'exakt: β=3/5' in text and 'Differenz=0.000e+0' in text, text)
    page.click('[data-endpoint="1"]')
    text = page.inner_text('#calc')
    check('manual endpoint distinguishes Ioo and Icc', 'Ioo (−1,1): false' in text and 'Icc [−1,1]: true' in text and 'endliches positives u erzeugt diesen Endpunkt: false' in text, text)
    check('player initial', page.inner_text('#step-count') == 'Schritt 1/3', page.inner_text('#step-count'))
    page.click('#next')
    check('player next', page.inner_text('#step-count') == 'Schritt 2/3', page.inner_text('#step-count'))
    page.click('#reset')
    check('player reset', page.inner_text('#step-count') == 'Schritt 1/3', page.inner_text('#step-count'))
    mobile = browser.new_page(viewport={'width': 390, 'height': 844})
    wire(mobile, 'mobile')
    mobile.goto(base + '/proofs/ssz-v26-freq-betarec-mem-icc.html', wait_until='domcontentloaded', timeout=60000)
    mobile.click('[data-preset="-8"]')
    text = mobile.inner_text('#calc')
    check('mobile preset u=1/256', 'exakt: β=-255/257, β+1=2/257, 1−β=512/257, Ioo=true, Icc=true' in text, text)
    overflow = mobile.evaluate('document.documentElement.scrollWidth - document.documentElement.clientWidth')
    check('mobile no horizontal overflow', overflow <= 1, overflow)
    mobile.click('#next')
    check('mobile player', mobile.inner_text('#step-count') == 'Schritt 2/3', mobile.inner_text('#step-count'))
    browser.close()

check('no console errors', not report['consoleErrors'], report['consoleErrors'][:3])
check('no page errors', not report['pageErrors'], report['pageErrors'][:3])
check('no response errors', not report['responseErrors'], report['responseErrors'][:3])
report['ok'] = all(c['ok'] for c in report['checks'])
report['passed'] = sum(c['ok'] for c in report['checks'])
report['total'] = len(report['checks'])
path = out / 'report.json'
path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
print('LIBRARY_TARGET_SMOKE', report['passed'], '/', report['total'], 'OK', report['ok'])
print('SHA256', hashlib.sha256(path.read_bytes()).hexdigest())
assert report['ok'] and (expected_commit is None or deployment['portalCommit'] == expected_commit)
