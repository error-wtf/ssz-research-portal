#!/usr/bin/env python3
"""Real-Chromium functional QA for every migrated individual proof page."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
import re
from pathlib import Path
from urllib.parse import urlsplit

from playwright.sync_api import sync_playwright

from portal_shell import SHELL_VERSION, SITE_JS_VERSION

ROOT = Path(__file__).resolve().parent.parent


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", nargs="?", default="http://127.0.0.1:36501")
    parser.add_argument("output", nargs="?", type=Path, default=ROOT / "data/proof-atlas/qa/portal-shell-browser")
    parser.add_argument("--only", help="optional substring filter for focused debugging")
    args = parser.parse_args()
    base = args.base.rstrip("/")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "screenshots").mkdir(exist_ok=True)
    pages = sorted((ROOT / "proofs").rglob("*.html"))
    if args.only:
        pages = [path for path in pages if args.only in path.name]
    reports = []
    link_targets = set()

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"), headless=True, args=["--no-sandbox"])
        for path in pages:
            rel = path.relative_to(ROOT).as_posix()
            context = browser.new_context(viewport={"width": 1280, "height": 900})
            page = context.new_page()
            row = {"path": rel, "checks": [], "consoleErrors": [], "pageErrors": [], "responseErrors": [], "math": {}}
            source_text = path.read_text(encoding="utf-8")
            outside_code = re.sub(r"<(pre|code|script|style)\b[^>]*>.*?</\1\s*>", "", source_text, flags=re.DOTALL | re.IGNORECASE)
            mathjax_expected = bool(re.search(r"\\[\(\[]", outside_code))
            row["math"]["mathjaxExpected"] = mathjax_expected

            def check(name, condition, detail=""):
                row["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:500]})

            page.on("console", lambda message: row["consoleErrors"].append(message.text) if message.type == "error" else None)
            page.on("pageerror", lambda error: row["pageErrors"].append(str(error)))
            page.on("response", lambda response: row["responseErrors"].append(f"{response.status} {response.url}") if response.status >= 400 else None)
            try:
                response = page.goto(f"{base}/{rel}", wait_until="load", timeout=30000)
                check("http-200", response and response.status == 200, response.status if response else "no response")
                page.wait_for_selector(".nav-links a[aria-current='page']", timeout=10000, state="attached")
                check("single-main", page.locator("main.proof-detail").count() == 1)
                check("theorem-heading", page.locator("main.proof-detail h1").first.is_visible())
                check("single-native-navigation", page.locator("nav.site-nav").count() == 1)
                active = page.locator(".nav-links a[aria-current='page']")
                check("proofs-active", active.count() == 1 and active.first.inner_text().strip() == "Proofs", active.all_inner_texts())
                check("active-proofs-href", active.count() == 1 and (active.first.get_attribute("href") or "").endswith("proofs.html"), active.first.get_attribute("href") if active.count() else "missing")
                check("full-generated-menu", page.locator(".nav-links a").count() >= 20, page.locator(".nav-links a").count())
                check("breadcrumb", page.locator("nav.breadcrumbs").count() == 1 and page.locator("nav.breadcrumbs [aria-current='page']").count() == 1)
                check("shared-footer", page.locator("footer.footer").count() == 1 and page.locator("footer.footer").is_visible())
                check("no-generated-explanation", page.locator("main[data-no-generated-explanation]").count() == 1)
                check("no-generic-reading-compass", page.locator("#reading-compass").count() == 0)
                try:
                    mathjax_ok = page.evaluate("""async () => {
                      if (!window.MathJax || !MathJax.startup) return false;
                      return await Promise.race([
                        MathJax.startup.promise.then(() => true),
                        new Promise(resolve => setTimeout(() => resolve(false), 5000))
                      ]);
                    }""")
                except Exception as error:
                    mathjax_ok = False
                    row["math"]["mathjaxError"] = str(error)
                containers = page.locator("mjx-container").count()
                row["math"]["mathjaxContainers"] = containers
                check("mathjax-startup", mathjax_ok)
                check("mathjax-rendered", not mathjax_expected or containers > 0, {"expected": mathjax_expected, "containers": containers})

                def computed(selector, properties):
                    return page.evaluate("""({selector, properties}) => {
                      const element = document.querySelector(selector);
                      if (!element) return null;
                      const style = getComputedStyle(element);
                      return Object.fromEntries(properties.map(property => [property, style[property]]));
                    }""", {"selector": selector, "properties": properties})

                formula = computed("main.proof-detail .formula", ["display", "whiteSpace", "textAlign", "padding", "borderTopWidth", "backgroundColor", "minHeight"])
                if formula is not None:
                    check("computed-formula-reset", formula == {"display": "block", "whiteSpace": "normal", "textAlign": "left", "padding": "0px", "borderTopWidth": "0px", "backgroundColor": "rgba(0, 0, 0, 0)", "minHeight": "0px"}, formula)
                controls = computed("main.proof-detail .controls", ["padding", "borderTopWidth", "backgroundColor"])
                if controls is not None:
                    check("computed-controls-reset", controls == {"padding": "0px", "borderTopWidth": "0px", "backgroundColor": "rgba(0, 0, 0, 0)"}, controls)
                dark_theme = page.evaluate("document.documentElement.dataset.theme") == "dark"
                expected_node = ({"fill": "rgb(29, 45, 73)", "stroke": "rgb(120, 220, 232)", "strokeWidth": "1.5px"} if dark_theme else
                                 {"fill": "rgb(226, 232, 240)", "stroke": "rgb(37, 99, 235)", "strokeWidth": "1.5px"})
                expected_edge = ({"fill": "none", "stroke": "rgb(142, 164, 199)", "strokeWidth": "2px"} if dark_theme else
                                 {"fill": "none", "stroke": "rgb(82, 97, 116)", "strokeWidth": "2px"})
                node = computed("main.proof-detail .node", ["fill", "stroke", "strokeWidth"])
                if node is not None:
                    check("computed-node-restored", node == expected_node, {"expected": expected_node, "actual": node})
                edge = computed("main.proof-detail .edge", ["fill", "stroke", "strokeWidth"])
                if edge is not None:
                    check("computed-edge-restored", edge == expected_edge, {"expected": expected_edge, "actual": edge})
                header_cell = computed("main.proof-detail th", ["position", "textTransform", "letterSpacing"])
                if header_cell is not None:
                    check("computed-table-header-static", header_cell == {"position": "static", "textTransform": "none", "letterSpacing": "normal"}, header_cell)
                assistive = computed("main.proof-detail mjx-assistive-mml", ["width", "height", "overflow"])
                if assistive is not None:
                    check("computed-assistive-mathml-clipped", assistive == {"width": "1px", "height": "1px", "overflow": "hidden"}, assistive)

                def check_mathjax_contrast(label):
                    if not page.locator("main.proof-detail mjx-container svg").count():
                        return
                    values = page.evaluate("""() => {
                      const probe = document.createElement('span');
                      probe.style.color = 'var(--text)';
                      document.body.appendChild(probe);
                      const expectedColor = getComputedStyle(probe).color;
                      const rows = [...document.querySelectorAll('main.proof-detail mjx-container svg')].map(svg => {
                        // MathJax font cache: formula-heavy pages emit svgs whose only
                        // glyph-bearing child is <use> referencing the shared cache
                        // instead of an inline <g>. Check the same contrast invariants
                        // on whichever glyph element is present.
                        const glyph = svg.querySelector('g') || svg.querySelector('use');
                        if (!glyph) return null;
                        const svgStyle = getComputedStyle(svg);
                        const glyphStyle = getComputedStyle(glyph);
                        return {
                          color: svgStyle.color,
                          expectedColor,
                          fill: glyphStyle.fill,
                          stroke: glyphStyle.stroke,
                          background: svgStyle.backgroundColor,
                          border: svgStyle.borderTopWidth,
                          radius: svgStyle.borderRadius,
                          width: svg.getBoundingClientRect().width,
                          height: svg.getBoundingClientRect().height,
                          rendered: svg.getClientRects().length > 0
                        };
                      }).filter(row => row !== null);
                      probe.remove();
                      return rows;
                    }""")
                    def readable(row):
                        return (
                            row["color"] == row["expectedColor"] == row["fill"] == row["stroke"]
                            and row["background"] == "rgba(0, 0, 0, 0)"
                            and row["border"] == "0px" and row["radius"] == "0px"
                            and (not row["rendered"] or (row["width"] > 0 and row["height"] > 0))
                        )
                    check(label, bool(values) and all(readable(row) for row in values), {"containers": len(values), "first": values[:1]})

                check_mathjax_contrast("computed-mathjax-light-contrast")
                light_background = page.evaluate("getComputedStyle(document.body).backgroundColor")
                page.locator(".nav-links [data-theme-toggle]").first.click()
                page.wait_for_timeout(80)
                dark = page.evaluate("document.documentElement.dataset.theme") == "dark"
                dark_background = page.evaluate("getComputedStyle(document.body).backgroundColor")
                check("theme-dark", dark and dark_background != light_background, f"{light_background} -> {dark_background}")
                check_mathjax_contrast("computed-mathjax-dark-contrast")
                breadcrumb_contrast = page.evaluate("""() => {
                  const link = document.querySelector('nav.breadcrumbs a');
                  if (!link) return null;
                  const probe = document.createElement('span');
                  probe.style.color = 'var(--proof-accent)';
                  document.body.appendChild(probe);
                  const result = {link: getComputedStyle(link).color, accent: getComputedStyle(probe).color};
                  probe.remove();
                  return result;
                }""")
                check("computed-dark-breadcrumb-contrast", breadcrumb_contrast is not None and breadcrumb_contrast["link"] == breadcrumb_contrast["accent"] == "rgb(120, 220, 232)", breadcrumb_contrast)
                if path.name in ("rh-endpoint-c-positive.html", "elem-mellin-nonzero.html"):
                    page.screenshot(path=str(out / "screenshots" / f"{path.stem}-dark.png"), full_page=False)
                page.locator(".nav-links [data-theme-toggle]").first.click()
                page.wait_for_timeout(80)
                check("theme-light-restore", page.evaluate("document.documentElement.dataset.theme") != "dark")
                if path.name in ("rh-endpoint-c-positive.html", "elem-mellin-nonzero.html"):
                    page.screenshot(path=str(out / "screenshots" / f"{path.stem}-desktop.png"), full_page=False)

                def snapshot():
                    return page.evaluate("""() => {
                      const main = document.querySelector('main.proof-detail');
                      return JSON.stringify({text: main.innerText, svg: [...main.querySelectorAll('svg')].map(x => x.outerHTML), values: [...main.querySelectorAll('output,pre')].map(x => x.textContent)});
                    }""")

                sliders = page.locator("main.proof-detail input[type='range']:visible")
                tested = 0
                available = 0
                for index in range(sliders.count()):
                    slider = sliders.nth(index)
                    element_id = slider.get_attribute("id") or ""
                    if element_id in ("step-slider", "speed") or "step" in element_id.lower() or "speed" in element_id.lower():
                        continue
                    available += 1
                    if tested >= 2:
                        continue
                    page.reload(wait_until="load")
                    page.wait_for_selector(".nav-links a[aria-current='page']", timeout=10000, state="attached")
                    page.wait_for_timeout(250)
                    slider = page.locator(f"#{element_id}") if element_id else page.locator("main.proof-detail input[type='range']:visible").nth(index)
                    before = snapshot()
                    changed = slider.evaluate("""el => {
                      const min = Number(el.min || 0), max = Number(el.max || 100), current = Number(el.value);
                      if (!Number.isFinite(min) || !Number.isFinite(max) || min === max) return false;
                      el.value = String(current === min ? max : min);
                      el.dispatchEvent(new Event('input', {bubbles: true}));
                      el.dispatchEvent(new Event('change', {bubbles: true}));
                      return true;
                    }""")
                    page.wait_for_timeout(120)
                    after = snapshot()
                    check(f"math-slider-{element_id or index}-updates", changed and before != after, {"beforeBytes": len(before), "afterBytes": len(after)})
                    tested += 1
                row["math"]["parameterSlidersAvailable"] = available
                row["math"]["parameterSlidersTested"] = tested

                player = page.locator(".proof-player").first
                if player.count() and player.locator(".step").count() > 1:
                    before_index = player.evaluate("root => [...root.querySelectorAll('.step')].findIndex(x => x.classList.contains('active'))")
                    player.locator("#next").click()
                    page.wait_for_timeout(60)
                    after_index = player.evaluate("root => [...root.querySelectorAll('.step')].findIndex(x => x.classList.contains('active'))")
                    check("proof-player-next", after_index == before_index + 1, f"{before_index} -> {after_index}")
                    player.locator("#prev").click()
                    page.wait_for_timeout(60)
                    restored = player.evaluate("root => [...root.querySelectorAll('.step')].findIndex(x => x.classList.contains('active'))")
                    check("proof-player-previous", restored == before_index, f"{after_index} -> {restored}")
                elif page.locator("section#proof-player #player-full").count():
                    before_text = page.locator("section#proof-player .step.active").first.inner_text()
                    page.locator("section#proof-player #next").click()
                    page.wait_for_timeout(60)
                    after_text = page.locator("section#proof-player .step.active").first.inner_text()
                    check("custom-proof-player-next", before_text != after_text)

                page.set_viewport_size({"width": 390, "height": 844})
                page.reload(wait_until="load")
                page.wait_for_selector(".nav-links a[aria-current='page']", timeout=10000, state="attached")
                page.wait_for_timeout(100)
                dimensions = page.evaluate("({scroll: document.documentElement.scrollWidth, inner: window.innerWidth})")
                check("mobile-no-horizontal-overflow", dimensions["scroll"] <= dimensions["inner"] + 1, dimensions)
                tables_section_local = page.evaluate("""() => {
                  const tables = [...document.querySelectorAll('main.proof-detail table')];
                  return tables.every(table => {
                    let parent = table.parentElement;
                    while (parent && !parent.matches('main.proof-detail')) {
                      if (parent.tagName === 'SECTION') return getComputedStyle(parent).overflowX === 'auto';
                      parent = parent.parentElement;
                    }
                    return false;
                  });
                }""")
                check("mobile-tables-section-local-scroll", tables_section_local)
                toggle = page.locator(".menu-toggle")
                check("mobile-menu-toggle-visible", toggle.is_visible())
                toggle.click()
                check("mobile-menu-opens", page.locator(".nav-links.open").count() == 1 and toggle.get_attribute("aria-expanded") == "true")
                page.keyboard.press("Escape")
                check("mobile-menu-escape", page.locator(".nav-links.open").count() == 0 and toggle.get_attribute("aria-expanded") == "false")
                if path.name in ("rh-endpoint-c-positive.html", "elem-mellin-nonzero.html"):
                    page.screenshot(path=str(out / "screenshots" / f"{path.stem}-mobile.png"), full_page=False)

                row["math"]["desktopSliderSnapshotBytes"] = len(snapshot())
                links = page.evaluate("[...document.querySelectorAll('a[href],link[href],script[src]')].map(el => el.href || el.src)")
                link_targets.update(links)
            except Exception as error:
                check("page-completed", False, str(error))
            row["ok"] = all(item["ok"] for item in row["checks"]) and not row["consoleErrors"] and not row["pageErrors"] and not row["responseErrors"]
            reports.append(row)
            context.close()
            failed = [item["name"] for item in row["checks"] if not item["ok"]]
            print(f"PAGE {rel} ok={row['ok']} failed={failed} console={len(row['consoleErrors'])} pageerrors={len(row['pageErrors'])}", flush=True)

        link_rows = []
        request = browser.new_context().request
        for url in sorted(link_targets):
            parsed = urlsplit(url)
            if parsed.netloc != urlsplit(base).netloc:
                continue
            try:
                response = request.get(url, timeout=15000)
                link_rows.append({"url": url, "status": response.status, "ok": response.status < 400})
            except Exception as error:
                link_rows.append({"url": url, "status": None, "ok": False, "error": str(error)})
        browser.close()

    failed_links = [row for row in link_rows if not row["ok"]]
    report = {
        "schemaVersion": 1,
        "mode": "local-chromium-portal-shell",
        "testedAt": datetime.now(timezone.utc).isoformat(),
        "testedAssets": {
            "shellVersion": SHELL_VERSION,
            "siteJsVersion": SITE_JS_VERSION,
            "proofPageCssSha256": sha(ROOT / "assets/css/proof-page.css"),
            "proofPageJsSha256": sha(ROOT / "assets/js/proof-page.js"),
            "siteJsSha256": sha(ROOT / "assets/js/site.js"),
            "qaScriptSha256": sha(Path(__file__).resolve()),
        },
        "base": base,
        "ok": all(row["ok"] for row in reports) and not failed_links,
        "pageCount": len(reports),
        "passedPageCount": sum(row["ok"] for row in reports),
        "checkCount": sum(len(row["checks"]) for row in reports),
        "pages": reports,
        "uniqueLocalLinksChecked": len(link_rows),
        "links": link_rows,
        "failedLinks": failed_links,
        "scope": "Functional shell and existing interaction smoke QA. This does not replace declaration-specific mathematical review, kernel replay, independent replication or public deployment evidence.",
    }
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "pages": f"{report['passedPageCount']}/{report['pageCount']}", "checks": report["checkCount"], "links": len(link_rows), "failedLinks": len(failed_links), "report": str(out / "report.json")}, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
