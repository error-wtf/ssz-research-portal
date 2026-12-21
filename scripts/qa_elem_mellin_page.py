#!/usr/bin/env python3

def main():
    import cmath, json, math, os, re, sys
    from pathlib import Path
    from playwright.sync_api import sync_playwright

    BASE=sys.argv[1].rstrip('/')+'/proofs/elem-mellin-nonzero.html'
    OUT=Path(sys.argv[2]); OUT.mkdir(parents=True,exist_ok=True)
    report={'checks':[], 'consoleErrors':[], 'pageErrors':[]}
    def check(name,cond,detail=''):
        report['checks'].append({'name':name,'ok':bool(cond),'detail':detail})
        if not cond: raise AssertionError(f'{name}: {detail}')
    def value(text,label):
        m=re.search(re.escape(label)+r'\s*=\s*([0-9.]+(?:e[+-][0-9]+)?)',text,re.I)
        return float(m.group(1)) if m else None
    with sync_playwright() as p:
        browser=p.chromium.launch(executable_path=os.environ.get('CHROMIUM_BIN','/usr/bin/chromium'),headless=True,args=['--no-sandbox'])
        page=browser.new_page(viewport={'width':1440,'height':1000})
        page.on('console',lambda m: report['consoleErrors'].append(m.text) if m.type=='error' else None)
        page.on('pageerror',lambda e: report['pageErrors'].append(str(e)))
        page.goto(BASE,wait_until='domcontentloaded'); page.wait_for_timeout(500)
        check('five proof steps',page.locator('.step').count()==5,str(page.locator('.step').count()))
        check('five exact zero-family markers',page.locator('#zero-family circle').count()==5,str(page.locator('#zero-family circle').count()))
        text=page.locator('#calc').inner_text()
        check('default off-axis applicable','Re(s) ≠ 0: true' in text,text)
        s=0.5+4j
        def cp(base): return cmath.exp(s*math.log(base))
        expected=abs(-cp(1.2)*(cp(1.25)-1)**2/s)
        actual=value(text,'|F(s)|')
        check('independent complex evaluation',actual is not None and math.isclose(actual,expected,rel_tol=1e-9,abs_tol=1e-12),f'browser={actual} python={expected}')
        page.locator('#zero-one').click(); text=page.locator('#calc').inner_text()
        residual=value(text,'|F(s)|')
        check('k=1 counterexample hypothesis false','Re(s) ≠ 0: false' in text,text)
        check('k=1 numerical residual small',residual is not None and residual<1e-8,str(residual))
        check('k=1 exact family labelled','Wie Familienmitglied' in text,text)
        page.locator('#off-axis').click(); check('off-axis button restores applicability','Re(s) ≠ 0: true' in page.locator('#calc').inner_text())
        page.locator('#sigma').evaluate('(e)=>{e.value="-0.5";e.dispatchEvent(new Event("input",{bubbles:true}))}')
        check('negative real part applicable','Re(s) ≠ 0: true' in page.locator('#calc').inner_text())
        page.locator('#zero-origin').click(); text=page.locator('#calc').inner_text()
        check('origin defined zero',value(text,'|F(s)|')==0,text)
        check('origin wording is precise','Definierter Wert F(0)=0' in text and 'Numerik rundet' not in text,text)
        page.screenshot(path=str(OUT/'elem-mellin-desktop.png'),full_page=False)
        page.reload(wait_until='domcontentloaded'); page.wait_for_timeout(300)
        for _ in range(3): page.locator('#next').click()
        check('player reaches contradiction step','4. q' in page.locator('.step.active h3').inner_text(),page.locator('.step.active h3').inner_text())
        check('player synchronizes axis example','Wie Familienmitglied' in page.locator('#calc').inner_text(),page.locator('#calc').inner_text())
        check('player sync label','Synchronisiert mit Beweisschritt 4' in page.locator('#sync-note').inner_text(),page.locator('#sync-note').inner_text())
        page.locator('#tau').evaluate('(e)=>{e.value=String(2*Math.PI/Math.log(1.25)*(1+5e-10));e.dispatchEvent(new Event("input",{bubbles:true}))}')
        text=page.locator('#calc').inner_text()
        check('near miss is not labelled as family member','Kein exaktes Familienmitglied' in text and 'Wie Familienmitglied' not in text,text)
        mobile=browser.new_page(viewport={'width':390,'height':844},is_mobile=True,has_touch=True)
        mobile.on('console',lambda m: report['consoleErrors'].append(m.text) if m.type=='error' else None)
        mobile.on('pageerror',lambda e: report['pageErrors'].append(str(e)))
        mobile.goto(BASE,wait_until='domcontentloaded'); mobile.wait_for_timeout(400)
        dims=mobile.evaluate('({scroll:document.documentElement.scrollWidth,inner:innerWidth})')
        check('mobile no horizontal overflow',dims['scroll']<=390 and dims['inner']<=390,str(dims))
        mobile.screenshot(path=str(OUT/'elem-mellin-mobile.png'),full_page=False)
        browser.close()
    report['ok']=all(x['ok'] for x in report['checks']) and not report['consoleErrors'] and not report['pageErrors']
    (OUT/'report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2,ensure_ascii=False))
    if not report['ok']: raise SystemExit(1)

if __name__ == "__main__":
    main()
