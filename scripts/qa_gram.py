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
    paths = ['assets/js/gram.js', 'assets/css/optics-lab.css']
    for path in paths:
        data=Path(path).read_bytes()
        if len(sys.argv)>1:
            res=p.request.get(base+path)
            assert res.ok and res.body()==data,path
        assets[path]=hashlib.sha256(data).hexdigest()
    errors = []
    p.on('pageerror', lambda e: errors.append(str(e)))
    for f in sorted(Path('proofs').glob('gram-*.html')):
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
            "gramMat": (1,1,5), "volumeZ": (5,1,4),
            "gramMat_isHermitian": (1.5,1.5,0), "gramMat_quadForm_eq": (8,4,4),
            "gramMat_posDef_of_injective": (0,4,4), "volumeZ_pos_of_injective": (4,5,9),
            "volumeZ_ne_zero_of_injective": (2,4,.25),
            "det_gramMat_basis_change": (-1,4,4), "volume_ratio_eq_Z_ratio": (1,4,.25)
        }[chart.get_attribute('data-name')]
        actual = [float(t.rsplit(' = ',1)[1].replace(',','.'))
                  for t in p.locator('#readings div').all_text_contents()]
        assert all(x==float(format(y, ".6g")) for x,y in zip(actual,expected)), (f,actual)
        initial = chart.inner_html()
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
        if chart.get_attribute('data-name') in ('gramMat','volumeZ'):
            assert 'Fläche 2' in p.inner_text('#geometry')
            p.locator('input').nth(int(chart.get_attribute('data-name')=='gramMat')).fill('0')
            assert 'Fläche 0' in p.inner_text('#geometry')
            assert p.locator('#shape').evaluate('el => el.getBBox().height')==0
            p.click('#reset')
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
