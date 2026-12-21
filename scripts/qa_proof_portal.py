#!/usr/bin/env python3

def main():
    import json
    import os
    from pathlib import Path
    import re
    import sys
    from urllib.request import urlopen
    from playwright.sync_api import sync_playwright

    BASE = sys.argv[1].rstrip('/')
    OUT = Path(sys.argv[2])
    OUT.mkdir(parents=True, exist_ok=True)
    report = {'base': BASE, 'checks': [], 'consoleErrors': [], 'pageErrors': [], 'responseErrors': [], 'screenshots': [], 'overflow': {}}
    manifest = json.loads(urlopen(BASE + '/data/proof-atlas/manifest.json', timeout=30).read())
    expected_commit = manifest.get('shortCommit') or manifest['commit'][:7]
    report['expectedSourceCommit'] = expected_commit

    def ok(name, condition, detail=''):
        report['checks'].append({'name': name, 'ok': bool(condition), 'detail': detail})
        if not condition:
            raise AssertionError(f'{name}: {detail}')

    def shot(page, name, locator=None):
        path = OUT / name
        if locator:
            locator.scroll_into_view_if_needed()
        page.screenshot(path=str(path), full_page=False)
        report['screenshots'].append(str(path))

    def wire(page, label):
        page.on('console', lambda msg: report['consoleErrors'].append({'page': label, 'type': msg.type, 'text': msg.text, 'location': msg.location}) if msg.type == 'error' else None)
        page.on('pageerror', lambda err: report['pageErrors'].append({'page': label, 'text': str(err)}))
        page.on('response', lambda response: report['responseErrors'].append({'page': label, 'status': response.status, 'url': response.url}) if response.status >= 400 else None)

    def range_value(page, selector, value):
        page.locator(selector).evaluate('(el, value) => { el.value = String(value); el.dispatchEvent(new Event("input", {bubbles:true})); }', value)

    def number_after(text, label):
        match = re.search(re.escape(label) + r'\s*[:=]?\s*([0-9]+(?:\.[0-9]+)?(?:e[+-]?[0-9]+)?)', text, re.I)
        return float(match.group(1)) if match else None

    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=os.environ.get('CHROMIUM_BIN', '/usr/bin/chromium'), headless=True, args=['--no-sandbox'])
        desktop = browser.new_context(viewport={'width': 1440, 'height': 1000}, device_scale_factor=1)
        page = desktop.new_page(); wire(page, 'home-desktop')
        page.goto(BASE + '/index.html', wait_until='domcontentloaded', timeout=60000)
        page.wait_for_function("document.querySelectorAll('.home-atlas-result').length > 0", timeout=90000)
        ok('home has seven domain filters', page.locator('.home-atlas-domain').count() == 7, str(page.locator('.home-atlas-domain').count()))
        ok('home has declarations', page.locator('.home-atlas-result').count() > 0)
        ok('home shows current commit', expected_commit in page.locator('#home-atlas-commit').inner_text(), page.locator('#home-atlas-commit').inner_text())
        shot(page, 'home-desktop.png', page.locator('#proof-library'))
        page.locator('#home-atlas-search').fill('tick_unit_circle')
        page.wait_for_timeout(700)
        ok('search finds tick_unit_circle', page.locator('.home-atlas-result', has_text='tick_unit_circle').count() >= 1)
        page.locator('.home-atlas-result', has_text='tick_unit_circle').first.click()
        page.wait_for_function("document.querySelector('#home-atlas-detail-title').textContent.includes('tick_unit_circle')")
        ok('detail source link', 'DiscreteSagnacTicks.lean' in page.locator('#home-atlas-detail-source').get_attribute('href'))
        ok('curated preview button visible', page.locator('#home-atlas-preview').is_visible())
        page.locator('#home-atlas-preview').click()
        page.wait_for_timeout(1200)
        ok('curated iframe visible', page.locator('#home-atlas-frame').is_visible())
        shot(page, 'home-search-desktop.png', page.locator('#proof-library'))
        if page.locator('#home-atlas-player-box').is_visible():
            before = page.locator('#home-atlas-step-meta').inner_text()
            page.locator('#home-atlas-next-step').click()
            after = page.locator('#home-atlas-step-meta').inner_text()
            ok('home source player advances', before != after, before + ' -> ' + after)

        page.goto(BASE + '/proofs/tick-unit-circle.html', wait_until='domcontentloaded')
        page.wait_for_timeout(400)
        text = page.locator('#calc').inner_text()
        value = number_after(text, 'β²+D²')
        ok('tick unit circle numeric identity', value is not None and abs(value - 1) < 1e-9, text)
        old = text
        range_value(page, '#a', 4)
        ok('tick parameter updates', page.locator('#calc').inner_text() != old)
        active_before = page.locator('.step.active h3').inner_text()
        page.locator('#next').click()
        active_after = page.locator('.step.active h3').inner_text()
        ok('tick proof player advances', active_before != active_after)
        shot(page, 'tick-unit-circle-desktop.png', page.locator('#visualization'))

        page.goto(BASE + '/proofs/betaofratio-mul.html', wait_until='domcontentloaded')
        page.wait_for_timeout(300)
        text = page.locator('#calc').inner_text()
        difference = number_after(text, 'Differenz:')
        ok('beta composition numeric identity', difference is not None and difference < 1e-9, text)
        shot(page, 'betaofratio-mul-desktop.png', page.locator('#visualization'))

        page.goto(BASE + '/proofs/fixed-budget-step.html', wait_until='domcontentloaded')
        page.wait_for_timeout(300)
        text = page.locator('#calc').inner_text()
        deviation = number_after(text, 'Abweichung=')
        ok('budget step numeric identity', deviation is not None and deviation < 1e-9, text)
        shot(page, 'fixed-budget-step-desktop.png', page.locator('#visualization'))

        page.goto(BASE + '/proofs/fixed-budget-not-closed.html', wait_until='domcontentloaded')
        page.wait_for_timeout(300)
        ok('counterexample has three candidates', page.locator('#rows tr').count() == 3)
        ok('counterexample refuses every candidate', 'ja' not in page.locator('#rows').inner_text().lower(), page.locator('#rows').inner_text())
        shot(page, 'fixed-budget-not-closed-desktop.png', page.locator('#visualization'))

        page.goto(BASE + '/proofs/riemannhypothesis-of-elem-producer.html', wait_until='domcontentloaded')
        page.wait_for_timeout(300)
        ok('RH page marks conditional scope', 'BEDINGTER SATZ' in page.locator('header').inner_text())
        ok('RH review is linked', 'Bedingte Herleitung unabhängig geprüft' in page.locator('#review-status').inner_text())
        ok('RH visualisation computes contradiction', 'Off-Axis-Widerspruch anwendbar' in page.locator('#viz-calc').inner_text(), page.locator('#viz-calc').inner_text())
        shot(page, 'rh-elem-producer-desktop.png', page.locator('#visualization'))

        page.goto(BASE + '/proof-atlas.html', wait_until='domcontentloaded')
        page.wait_for_function("document.querySelectorAll('#pa-tbody tr').length > 0", timeout=90000)
        ok('full atlas loads declaration rows', page.locator('#pa-tbody tr').count() > 0)
        ok('full atlas shows current commit', expected_commit in page.locator('#pa-commit').inner_text(), page.locator('#pa-commit').inner_text())
        atlas_step_before = page.locator('#pl-step-lbl').inner_text()
        page.locator('#pl-next').click()
        ok('full atlas curated player advances', page.locator('#pl-step-lbl').inner_text() != atlas_step_before)
        page.wait_for_timeout(400)
        ok('full atlas canvases have specific explanations', page.locator('.visual-explainer').count() >= 3, str(page.locator('.visual-explainer').count()))
        shot(page, 'proof-atlas-desktop.png', page.locator('#main'))

        mobile = browser.new_context(viewport={'width': 390, 'height': 844}, device_scale_factor=2, is_mobile=True, has_touch=True)
        mp = mobile.new_page(); wire(mp, 'home-mobile')
        mp.goto(BASE + '/index.html', wait_until='domcontentloaded', timeout=60000)
        mp.wait_for_function("document.querySelectorAll('.home-atlas-result').length > 0", timeout=90000)
        shot(mp, 'home-mobile.png', mp.locator('#proof-library'))
        report['overflow']['home-mobile'] = mp.evaluate('({scroll:document.documentElement.scrollWidth,inner:window.innerWidth})')
        dims = report['overflow']['home-mobile']
        ok('home mobile has no horizontal overflow', dims['scroll'] <= 390 and dims['inner'] <= 390, str(dims))
        mp.locator('#home-atlas-search').fill('betaOfRatio_mul')
        mp.wait_for_timeout(700)
        mp.locator('.home-atlas-result', has_text='betaOfRatio_mul').first.click()
        mp.wait_for_function("document.querySelector('#home-atlas-detail-title').textContent.includes('betaOfRatio_mul')")
        ok('mobile result click opens detail', 'betaOfRatio_mul' in mp.locator('#home-atlas-detail-title').inner_text())
        detail_bounds = mp.evaluate('''() => {
          const code = document.querySelector('#home-atlas-detail-file').getBoundingClientRect();
          const panel = document.querySelector('#home-atlas-detail-content').getBoundingClientRect();
          return {codeLeft:code.left,codeRight:code.right,codeWidth:code.width,
                  panelLeft:panel.left,panelRight:panel.right,panelWidth:panel.width};
        }''')
        report['overflow']['home-detail-source-mobile'] = detail_bounds
        ok('mobile detail source wraps inside its panel',
           detail_bounds['codeLeft'] >= detail_bounds['panelLeft'] - 1 and
           detail_bounds['codeRight'] <= detail_bounds['panelRight'] + 1,
           str(detail_bounds))
        shot(mp, 'home-detail-mobile.png', mp.locator('#home-atlas-detail-content'))
        mp.goto(BASE + '/proofs/tick-unit-circle.html', wait_until='domcontentloaded')
        mp.wait_for_timeout(300)
        shot(mp, 'tick-unit-circle-mobile.png', mp.locator('#visualization'))
        report['overflow']['tick-mobile'] = mp.evaluate('({scroll:document.documentElement.scrollWidth,inner:window.innerWidth})')
        dims = report['overflow']['tick-mobile']
        ok('proof mobile has no horizontal overflow', dims['scroll'] <= 390 and dims['inner'] <= 390, str(dims))
        mp.goto(BASE + '/proof-atlas.html', wait_until='domcontentloaded')
        mp.wait_for_function("document.querySelectorAll('#pa-tbody tr').length > 0", timeout=90000)
        report['overflow']['atlas-mobile'] = mp.evaluate('({scroll:document.documentElement.scrollWidth,inner:window.innerWidth})')
        dims = report['overflow']['atlas-mobile']
        ok('full atlas mobile has no horizontal overflow', dims['scroll'] <= 390 and dims['inner'] <= 390, str(dims))
        shot(mp, 'proof-atlas-mobile.png', mp.locator('#main'))
        browser.close()

    report['ok'] = all(c['ok'] for c in report['checks']) and not report['pageErrors'] and not report['consoleErrors'] and not report['responseErrors']
    (OUT / 'report.json').write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding='utf-8')
    lines = ['# Portal QA', '', f'Base: {BASE}', '', f"Checks: {sum(c['ok'] for c in report['checks'])}/{len(report['checks'])}", f"Console errors: {len(report['consoleErrors'])}", f"Page errors: {len(report['pageErrors'])}", '', '## Checks']
    lines += [f"- {'PASS' if c['ok'] else 'FAIL'} {c['name']} {c['detail']}" for c in report['checks']]
    lines += ['', '## Screenshots'] + [f'- `{path}`' for path in report['screenshots']]
    lines += ['', '## Overflow'] + [f'- {key}: {value}' for key, value in report['overflow'].items()]
    (OUT / 'report.md').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    print(json.dumps({'ok': report['ok'], 'checks': len(report['checks']), 'consoleErrors': report['consoleErrors'], 'pageErrors': report['pageErrors'], 'overflow': report['overflow'], 'report': str(OUT / 'report.md')}, indent=2, ensure_ascii=False))
    sys.exit(0 if report['ok'] else 1)

if __name__ == "__main__":
    main()
