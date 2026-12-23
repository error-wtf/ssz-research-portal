#!/usr/bin/env python3
"""Portal-wide light/dark theme functional and contrast audit.

Discovers central *.html and proofs/**/*.html. Checks actual theme toggles,
localStorage persistence, mobile access, computed contrast and plot-theme
responsiveness. Existing unrelated page errors are reported separately.
"""
import argparse
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import re
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent


def rgb(text):
    if not text:
        return None
    values = [float(value) for value in re.findall(r"[\d.]+", text)]
    if len(values) < 3:
        return None
    if text.strip().startswith("color(srgb"):
        channels = tuple(value * 255 for value in values[:3])
    else:
        channels = tuple(values[:3])
    alpha = values[3] if len(values) > 3 else 1.0
    return channels + (alpha,)


def composite(color, under):
    if color is None:
        return None
    if under is None or len(color) < 4 or color[3] >= 1:
        return color
    alpha = max(0.0, min(1.0, color[3]))
    return tuple(color[i] * alpha + under[i] * (1 - alpha) for i in range(3)) + (1.0,)


def luminance(color):
    if color is None:
        return None
    channels = []
    for value in color[:3]:
        value = value / 255
        channels.append(value / 12.92 if value <= 0.04045 else ((value + 0.055) / 1.055) ** 2.4)
    return 0.2126 * channels[0] + 0.7152 * channels[1] + 0.0722 * channels[2]


def contrast(foreground, background, under=None):
    if foreground is None or background is None:
        return None
    under_color = rgb(under) if isinstance(under, str) else under
    background = composite(background, under_color)
    foreground = composite(foreground, background)
    a, b = luminance(foreground), luminance(background)
    if a is None or b is None:
        return None
    hi, lo = max(a, b), min(a, b)
    return (hi + 0.05) / (lo + 0.05)


SNAPSHOT = r"""() => {
  const css = (el, prop) => el ? getComputedStyle(el)[prop] : null;
  const bg = el => {
    let node = el;
    while (node) {
      const value = css(node, 'backgroundColor');
      if (value && !['rgba(0, 0, 0, 0)', 'transparent'].includes(value)) return value;
      node = node.parentElement;
    }
    return css(document.body, 'backgroundColor');
  };
  const visible = el => {
    if (!el) return false;
    const style = getComputedStyle(el), rect = el.getBoundingClientRect();
    return style.display !== 'none' && style.visibility !== 'hidden' && rect.width > 0 && rect.height > 0;
  };
  const first = selector => [...document.querySelectorAll(selector)].find(visible) || null;
  const body = document.body, nav = first('.site-nav'), navLink = first('.nav-links a');
  const mainLink = first('main a'), muted = first('main .muted'), pre = first('main pre'), th = first('main th');
  const plot = [...document.querySelectorAll('main svg[viewBox]')].find(el => !el.closest('mjx-container') && visible(el));
  const plotRect = plot?.querySelector('rect'), plotLabel = plot?.querySelector('.label, text');
  return {
    theme: document.documentElement.dataset.theme || null,
    stored: localStorage.getItem('ssz-theme'),
    body: {color: css(body, 'color'), background: css(body, 'backgroundColor')},
    nav: navLink ? {color: css(navLink, 'color'), background: bg(navLink)} : null,
    mainLink: mainLink ? {color: css(mainLink, 'color'), background: bg(mainLink)} : null,
    muted: muted ? {color: css(muted, 'color'), background: bg(muted)} : null,
    pre: pre ? {color: css(pre, 'color'), background: css(pre, 'backgroundColor')} : null,
    th: th ? {color: css(th, 'color'), background: css(th, 'backgroundColor')} : null,
    plot: plot ? {background: css(plot, 'backgroundColor'), rect: plotRect ? css(plotRect, 'fill') : null,
                  label: plotLabel ? css(plotLabel, 'fill') : null} : null,
    overflow: [document.documentElement.scrollWidth, document.documentElement.clientWidth],
    toggles: [...document.querySelectorAll('[data-theme-toggle]')].filter(visible).length,
  };
}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("out", type=Path)
    parser.add_argument("--only", help="optional substring filter")
    parser.add_argument("--no-reload", action="store_true", help="skip persistence reload for focused debugging")
    args = parser.parse_args()
    base = args.base.rstrip("/")
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    (out / "screenshots").mkdir(exist_ok=True)
    files = sorted(ROOT.glob("*.html")) + sorted((ROOT / "proofs").rglob("*.html"))
    if args.only:
        files = [path for path in files if args.only in path.as_posix()]
    report = {"schemaVersion": 1, "base": base, "checkedAt": datetime.now(timezone.utc).isoformat(),
              "pageCount": len(files), "pages": [], "consoleErrors": [], "pageErrors": [], "responseErrors": [],
              "ok": False}
    screenshot_pages = {"index.html", "proofs.html", "proof-atlas.html", "euler-controller.html",
                        "proofs/xi-phase-a-derivative.html", "proofs/xi-phase-a-second.html", "proofs/xi-phase-a.html",
                        "proofs/xi-phase-p-derivative.html"}

    def contrast_row(page, theme, snap):
        rows = []
        for key in ("body", "nav", "mainLink", "muted", "pre", "th"):
            value = snap.get(key)
            if not value:
                continue
            ratio = contrast(rgb(value.get("color")), rgb(value.get("background")), snap["body"]["background"])
            rows.append({"page": page, "theme": theme, "element": key, "ratio": ratio,
                         "foreground": value.get("color"), "background": value.get("background"),
                         "ok": ratio is not None and ratio >= 4.5})
        plot = snap.get("plot")
        if plot:
            background = plot.get("rect") or plot.get("background")
            ratio = contrast(rgb(plot.get("label")), rgb(background), snap["body"]["background"])
            rows.append({"page": page, "theme": theme, "element": "plotLabel", "ratio": ratio,
                         "foreground": plot.get("label"), "background": background,
                         "ok": ratio is not None and ratio >= 4.5})
        return rows

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN", "/usr/bin/chromium"),
                                             headless=True, args=["--no-sandbox"])
        for path in files:
            rel = path.relative_to(ROOT).as_posix()
            row = {"path": rel, "checks": [], "contrasts": [], "errors": [], "themes": {}}
            report["pages"].append(row)

            def check(name, condition, detail=""):
                row["checks"].append({"name": name, "ok": bool(condition), "detail": str(detail)[:600]})

            context = browser.new_context(viewport={"width": 1440, "height": 1000})
            page = context.new_page()
            page.on("console", lambda msg, rel=rel: report["consoleErrors"].append({"page": rel, "text": msg.text}) if msg.type == "error" else None)
            page.on("pageerror", lambda error, rel=rel: report["pageErrors"].append({"page": rel, "text": str(error)}))
            page.on("response", lambda response, rel=rel: report["responseErrors"].append({"page": rel, "status": response.status, "url": response.url}) if response.status >= 400 else None)
            try:
                page.goto(f"{base}/{rel}", wait_until="domcontentloaded", timeout=45000)
                page.wait_for_timeout(700)
                try:
                    page.wait_for_selector("[data-theme-toggle]", timeout=5000, state="attached")
                except Exception:
                    pass
                initial_toggles = page.locator("[data-theme-toggle]").count()
                check("theme-toggle-present", initial_toggles >= 1, initial_toggles)
                if not initial_toggles:
                    row["errors"].append("no theme toggle")
                    context.close()
                    continue

                # Normalize to light without assuming an initial attribute.
                if page.evaluate("document.documentElement.dataset.theme") == "dark":
                    page.locator("[data-theme-toggle]").first.click()
                    page.wait_for_timeout(100)
                if page.evaluate("document.documentElement.dataset.theme") == "dark":
                    page.locator("[data-theme-toggle]").first.click()
                    page.wait_for_timeout(100)
                light = page.evaluate(SNAPSHOT)
                row["themes"]["light"] = light
                row["contrasts"].extend(contrast_row(rel, "light", light))
                check("light-body-contrast", all(x["ok"] for x in row["contrasts"] if x["theme"] == "light" and x["element"] == "body"),
                      [x for x in row["contrasts"] if x["theme"] == "light" and x["element"] == "body"])
                check("light-no-horizontal-overflow", light["overflow"][0] <= light["overflow"][1], light["overflow"])

                page.locator("[data-theme-toggle]").first.click()
                page.wait_for_timeout(150)
                dark = page.evaluate(SNAPSHOT)
                row["themes"]["dark"] = dark
                row["contrasts"].extend(contrast_row(rel, "dark", dark))
                check("theme-dark-selected", dark["theme"] == "dark" and dark["stored"] == "dark", {"theme": dark["theme"], "stored": dark["stored"]})
                check("theme-background-changes", dark["body"]["background"] != light["body"]["background"],
                      {"light": light["body"]["background"], "dark": dark["body"]["background"]})
                check("dark-contrast", all(x["ok"] for x in row["contrasts"] if x["theme"] == "dark"),
                      [x for x in row["contrasts"] if x["theme"] == "dark" and not x["ok"]])
                check("dark-no-horizontal-overflow", dark["overflow"][0] <= dark["overflow"][1], dark["overflow"])
                if light.get("plot") and dark.get("plot"):
                    check("plot-theme-responsive", light["plot"] != dark["plot"], {"light": light["plot"], "dark": dark["plot"]})

                if not args.no_reload:
                    page.reload(wait_until="domcontentloaded", timeout=45000)
                    page.wait_for_timeout(700)
                    persisted = page.evaluate(SNAPSHOT)
                    check("dark-persists-reload", persisted["theme"] == "dark" and persisted["stored"] == "dark",
                          {"theme": persisted["theme"], "stored": persisted["stored"]})
                    check("toggle-present-after-reload", persisted["toggles"] >= 1, persisted["toggles"])
                page.locator("[data-theme-toggle]").first.click()
                page.wait_for_timeout(150)
                restored = page.evaluate(SNAPSHOT)
                check("theme-light-restored", restored["theme"] != "dark" and restored["stored"] != "dark",
                      {"theme": restored["theme"], "stored": restored["stored"]})

                if rel in screenshot_pages:
                    page.screenshot(path=str(out / "screenshots" / f"{path.stem}-light.png"), full_page=False)
                    page.locator("[data-theme-toggle]").first.click()
                    page.wait_for_timeout(150)
                    page.screenshot(path=str(out / "screenshots" / f"{path.stem}-dark.png"), full_page=False)
                    page.locator("[data-theme-toggle]").first.click()
                    page.wait_for_timeout(100)

                page.set_viewport_size({"width": 390, "height": 844})
                page.wait_for_timeout(200)
                if page.locator("[data-theme-toggle]:visible").count() == 0:
                    menu = page.locator(".menu-toggle")
                    if menu.count():
                        menu.first.click()
                        page.wait_for_timeout(150)
                mobile_toggles = page.locator("[data-theme-toggle]:visible").count()
                check("mobile-theme-toggle-visible", mobile_toggles >= 1, mobile_toggles)
                if mobile_toggles:
                    before = page.evaluate("document.documentElement.dataset.theme")
                    page.locator("[data-theme-toggle]:visible").first.click()
                    page.wait_for_timeout(150)
                    after = page.evaluate("document.documentElement.dataset.theme")
                    check("mobile-theme-toggle-works", before != after, {"before": before, "after": after})
                    page.locator("[data-theme-toggle]:visible").first.click()
                    page.wait_for_timeout(100)
                mobile = page.evaluate(SNAPSHOT)
                check("mobile-no-horizontal-overflow", mobile["overflow"][0] <= mobile["overflow"][1], mobile["overflow"])
                if rel in screenshot_pages:
                    page.screenshot(path=str(out / "screenshots" / f"{path.stem}-mobile.png"), full_page=False)
            except Exception as error:
                row["errors"].append(str(error))
                check("page-completed", False, str(error))
            context.close()
            print(f"THEME {rel} checks={sum(x['ok'] for x in row['checks'])}/{len(row['checks'])} errors={row['errors']}", flush=True)
        browser.close()

    report["checkCount"] = sum(len(row["checks"]) for row in report["pages"])
    report["failedChecks"] = [{"page": row["path"], **check} for row in report["pages"] for check in row["checks"] if not check["ok"]]
    report["failedContrasts"] = [item for row in report["pages"] for item in row["contrasts"] if not item["ok"]]
    report["ok"] = not report["failedChecks"] and not report["failedContrasts"] and all(not row["errors"] for row in report["pages"])
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "pages": report["pageCount"], "checks": report["checkCount"],
                      "failedChecks": len(report["failedChecks"]), "failedContrasts": len(report["failedContrasts"]),
                      "consoleErrors": len(report["consoleErrors"]), "pageErrors": len(report["pageErrors"]),
                      "responseErrors": len(report["responseErrors"]), "report": str(out / "report.json")}, indent=2))
    raise SystemExit(0 if report["ok"] else 1)


if __name__ == "__main__":
    main()
