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
    paths = ['assets/js/sc01.js', 'assets/css/optics-lab.css']
    for path in paths:
        data=Path(path).read_bytes()
        if len(sys.argv)>1:
            res=p.request.get(base+path)
            assert res.ok and res.body()==data,path
        assets[path]=hashlib.sha256(data).hexdigest()
    errors = []
    p.on('pageerror', lambda e: errors.append(str(e)))
    for f in sorted(Path('proofs').glob('sc01-*.html')):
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
            "scaledLift": [
                        0.5,
                        1,
                        0
            ],
            "scaledClearer": [
                        2,
                        1,
                        0
            ],
            "volumeZ_id": [
                        2,
                        1,
                        1
            ],
            "volumeZ_smul_id": [
                        2,
                        4,
                        16
            ],
            "volumeZ_scaledLift_at": [
                        0.5,
                        0.25,
                        0.0625
            ],
            "volumeZ_ratio_scaledLift": [
                        0.0625,
                        16,
                        1
            ],
            "padicValRat_ratio_scaledLift": [
                        1,
                        4,
                        0
            ],
            "scaled_b_volume_eq": [
                        4,
                        2.772588722239781,
                        -2.772588722239781
            ],
            "scaled_minimal_clearer_isPIntegral": [
                        0.5,
                        2,
                        1
            ],
            "scaled_minimal_delta_eq": [
                        1,
                        2,
                        1.3862943611198906
            ],
            "scaled_cancellation_exact": [
                        2.772588722239781,
                        -2.772588722239781,
                        0
            ],
            "scaled_any_clearer_index_ge": [
                        2,
                        3,
                        1
            ],
            "scaled_cancellation_lower_bound": [
                        4.1588830833596715,
                        -2.772588722239781,
                        1.3862943611198906
            ],
            "general_scalar_rescaling_invariant": [
                        0,
                        -4,
                        4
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
        if chart.get_attribute('data-name')=='scaled_any_clearer_index_ge':
            buttons=p.locator('#matrix-grid button')
            assert buttons.count()==25
            for i in range(25):
                a,b=divmod(i,5)
                buttons.nth(i).click()
                state='zulässig' if 2**a%4==2**b%4==0 else 'nur Schranke erfüllt' if (2**a*2**b)%16==0 else 'Schranke verletzt'
                assert p.inner_text('#selection').endswith(state)
                assert p.locator('#matrix-grid [aria-pressed=true]').count()==1
            buttons.nth(4).click()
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
assert len(results)==14
print(json.dumps(results,indent=2))
