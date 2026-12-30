"""Run from portal root with Playwright, optionally passing a deployed revision."""
import math, hashlib, json, sys
from pathlib import Path
from datetime import datetime, timezone
from playwright.sync_api import sync_playwright

base = 'https://error-wtf.github.io/ssz-research-portal/'
results = {}
with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path='/usr/bin/chromium')
    p = browser.new_page()
    assets = {}
    paths = ['assets/js/fh02.js', 'assets/css/optics-lab.css']
    for path in paths:
        data=Path(path).read_bytes()
        if len(sys.argv)>1:
            res=p.request.get(base+path)
            assert res.ok and res.body()==data,path
        assets[path]=hashlib.sha256(data).hexdigest()
    errors = []
    p.on('pageerror', lambda e: errors.append(str(e)))
    for f in sorted(Path('proofs').glob('fh02-*.html')):
        url = base + str(f)
        live = len(sys.argv)>1
        response = p.goto(url+'?rev='+sys.argv[1] if live else f.resolve().as_uri())
        assert response.ok and response.body()==f.read_bytes(), f
        ident = f.stem[5:]
        record = json.loads(Path('data/proof-atlas/curation',ident+'.json').read_text())
        assert record['sourceHash'] in f.read_text(), f
        for width in (320,390,1280):
            p.set_viewport_size(dict(width=width,height=820))
            assert p.evaluate('document.documentElement.scrollWidth <= innerWidth'), (f,width)
        chart = p.locator('#chart')
        axis=p.locator('input:visible').first
        discrete=axis.get_attribute('step')=='1'
        samples=int(axis.get_attribute('max'))-int(axis.get_attribute('min'))+1 if discrete else 0
        assert chart.locator('polyline').count()==(0 if discrete else 3),f
        assert chart.locator('circle').count()==3*(samples+1),f
        assert p.locator('#readings div').count()==3,f
        expected = {
            "familyHeight_one": [
                        3,
                        0,
                        0
            ],
            "familyHeight_mul": [
                        -1.3862943611198906,
                        1.0986122886681096,
                        -0.287682072451781
            ],
            "familyHeight_inv": [
                        -1.3862943611198906,
                        1.3862943611198906,
                        0
            ],
            "familyHeight_div": [
                        -1.3862943611198906,
                        1.0986122886681096,
                        -2.484906649788
            ],
            "familyHeight_pow": [
                        2,
                        0.6931471805599453,
                        1.3862943611198906
            ],
            "familyHeight_const": [
                        -1.3333333333333333,
                        0.287682072451781,
                        -0.287682072451781
            ],
            "negExampleFamily": [
                        3,
                        9,
                        2
            ],
            "familyHeight_neg_example": [
                        -2.197224577336219,
                        -4.276666119016055,
                        0.013888888888888888
            ],
            "familyHeight_can_be_negative": [
                        2,
                        -8.55333223803211,
                        1
            ]
}[chart.get_attribute('data-name')]
        actual = [float(t.rsplit(' = ',1)[1].replace('.','').replace(',','.'))
                  for t in p.locator('#readings div').all_text_contents()]
        assert all(x==float(format(y, ".6g")) for x,y in zip(actual,expected)), (f,actual)
        initial = chart.inner_html()
        assert p.locator('#values tr').count()==samples
        assert p.locator('#values tr[aria-current=true] td').all_text_contents()==[
            t.rsplit(' = ',1)[1] for t in p.locator('#readings div').all_text_contents()]
        chart.evaluate("""svg=>{
            const pt=new DOMPoint(86,100).matrixTransform(svg.getScreenCTM());
            svg.dispatchEvent(new MouseEvent('click',{clientX:pt.x,clientY:pt.y}));
        }""")
        assert axis.input_value()==axis.get_attribute('min')
        p.click('#reset')
        for slider in p.locator('input:visible').all():
            default = slider.input_value()
            for limit in ('min','max'):
                slider.evaluate("(s,k)=>{s.value=s[k];s.dispatchEvent(new Event('input'))}",limit)
                if slider.input_value()!=default:
                    assert chart.inner_html()!=initial, f
                assert all(x not in p.locator('main').inner_text()+chart.inner_html()
                           for x in ('NaN','undefined','Infinity')), f
            p.click('#reset')
            assert chart.inner_html()==initial
        if chart.get_attribute('data-name')=='familyHeight_can_be_negative':
            grid=p.locator('#cells button')
            assert grid.count()==49
            assert 'Multiplikator 1/72' in p.inner_text('#sign-result')
            for i,sign in enumerate(grid.all_text_contents()):
                a,b=i%7-3,3-i//7
                h=-a*math.log(2)-b*math.log(3)
                assert sign==('0' if h==0 else '+' if h>0 else '−')
            for i,ratio in [(24,'1/1'),(35,'72/1'),(13,'1/72')]:
                grid.nth(i).click()
                assert 'Multiplikator '+ratio+' ·' in p.inner_text('#sign-result')
                assert grid.nth(i).get_attribute('aria-pressed')=='true'
        steps = p.locator('[data-step]')
        for i in range(1,steps.count()):
            p.click('#next')
            assert steps.nth(i).is_visible() and not steps.nth(i-1).is_visible()
        p.click('#prev')
        assert steps.nth(steps.count()-2).is_visible() and not errors, errors
        results[ident] = dict(url=url if live else str(f), httpStatus=response.status,
            checkedAt=datetime.now(timezone.utc).isoformat(),sourceHash=record['sourceHash'],
            contentSha256=hashlib.sha256(response.body()).hexdigest(),
            assetHashes=assets, steps=steps.count(),controls=p.locator('input:visible').count(),widths=[320,390,1280])
assert len(results)==9
print(json.dumps(results,indent=2))
