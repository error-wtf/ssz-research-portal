"""Shared native portal shell for individual mathematical research pages.

The mathematical <main> payload and every inline calculator are preserved
byte-for-byte. Only the common head, navigation, breadcrumb and footer change.
"""
from __future__ import annotations

from functools import lru_cache
import html
import json
from pathlib import Path
import re

SHELL_VERSION = "20261222.4"
SITE_CSS_VERSION = "20260805.16"
SITE_JS_VERSION = "20261222.3"
MATHJAX_VERSION = "20260803.5"

DOMAIN_LABELS = {
    "rh": "Riemann & Zahlentheorie",
    "ssz-core": "Segmented Spacetime",
    "ssz-m1": "M1 & Variationsrechnung",
    "ssz-v26-v27": "Euler & Sagnac",
    "ssz-versions": "Historische Fassungen",
    "mathverify": "Mathverify",
    "other": "Weitere Forschung",
}


def head_assets(prefix: str = "../") -> str:
    """Return the common portal and mathematical-page assets."""
    return f'''<link rel="stylesheet" href="{prefix}assets/css/site.css?v={SITE_CSS_VERSION}">
<link rel="stylesheet" href="{prefix}assets/css/proof-page.css?v={SHELL_VERSION}">
<script defer src="{prefix}assets/js/site.js?v={SITE_JS_VERSION}"></script>
<script defer src="{prefix}assets/js/mathjax-config.js?v={MATHJAX_VERSION}"></script>
<script defer src="{prefix}assets/vendor/mathjax/tex-svg.js"></script>
<script defer src="{prefix}assets/js/proof-page.js?v={SHELL_VERSION}"></script>'''


def head_meta(prefix: str, description: str) -> str:
    """Return the page description and the favicon link that every top-level page declares.

    Without the favicon link desktop browsers request /favicon.ico at the host root, which is a
    404 on a project pages site; without the description, link previews and search engines get
    no summary. The description text is escaped, so no generator has to pre-escape it.
    """
    return f'''<meta name="description" content="{html.escape(description, quote=True)}">
<link rel="icon" href="{prefix}favicon.ico">'''


def navigation(prefix: str = "../") -> str:
    """Return the shell placeholder; site.js supplies the canonical full menu."""
    return f'''<a class="skip-link" href="#main">Skip to content</a>
<nav class="site-nav" aria-label="Main navigation">
  <div class="nav-inner">
    <a class="brand" href="{prefix}index.html"><span class="brand-mark">Ξ</span><span><strong>Segmented Spacetime</strong><small>SSZ · RESEARCH PORTAL</small></span></a>
    <button class="nav-button menu-toggle" aria-expanded="false" aria-label="Open navigation">Menu</button>
    <div class="nav-links">
      <a href="{prefix}index.html">Overview</a>
      <a href="{prefix}proofs.html" aria-current="page">Proofs</a>
      <a href="{prefix}proof-atlas.html">Proof Atlas</a>
      <a href="{prefix}euler-controller.html">Euler Controller</a>
      <a href="{prefix}theory.html">Theory</a>
      <a href="{prefix}evidence.html">Evidence</a>
      <a href="{prefix}tests.html">Tests</a>
      <a href="{prefix}reproducibility.html">Reproduce</a>
      <button class="nav-button" data-theme-toggle aria-label="Toggle colour theme">◐ Theme</button>
    </div>
  </div>
</nav>'''


def footer(prefix: str = "../") -> str:
    """Return the shared footer used by the portal reference page."""
    return f'''<footer class="footer"><div class="footer-inner">
  <div><strong>Segmented Spacetime Research Portal</strong><p>Static, provenance-first documentation generated from the public SSZ research corpus. No trackers, database, backend, or browser token.</p></div>
  <div><strong>Research</strong><p><a href="{prefix}theory.html">Theory</a><br><a href="{prefix}tests.html">Tests</a><br><a href="{prefix}repositories.html">Repositories</a></p></div>
  <div><strong>Integrity</strong><p><a href="{prefix}reproducibility.html">Reproducibility</a><br><a href="{prefix}SCIENTIFIC_SCOPE.md">Scientific scope</a><br><a href="{prefix}CONFLICT_REPORT.md">Conflict report</a></p></div>
</div></footer>'''


@lru_cache(maxsize=4)
def page_metadata(root_string: str) -> dict[str, dict]:
    """Map curated page paths to their actual atlas domains and source files."""
    root = Path(root_string)
    atlas = root / "data/proof-atlas"
    declaration_domains = {}
    for path in sorted((atlas / "domains").glob("*.json")):
        payload = json.loads(path.read_text(encoding="utf-8"))
        for item in payload.get("items", []):
            declaration_domains[item["id"]] = item
    result: dict[str, dict] = {}
    for path in sorted((atlas / "curation").glob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        detail = record.get("detailPage") or {}
        page = detail.get("path")
        did = record.get("id")
        if not page or not did:
            continue
        declaration = declaration_domains.get(did, {})
        entry = result.setdefault(page, {"ids": [], "domains": set(), "files": set()})
        entry["ids"].append(did)
        if declaration.get("domain"):
            entry["domains"].add(declaration["domain"])
        if declaration.get("file"):
            entry["files"].add(declaration["file"])
    return result


def _text(fragment: str, limit: int = 160) -> str:
    value = html.unescape(re.sub(r"<[^>]+>", "", fragment))
    value = re.sub(r"\s+", " ", value).strip()
    return value[:limit]


def breadcrumb(root: Path, output_path: Path, page: str, prefix: str) -> str:
    """Derive Overview → Proofs → domain → module → theorem from real metadata."""
    relative = output_path.relative_to(root).as_posix()
    metadata = page_metadata(str(root)).get(relative, {})
    domains = sorted(metadata.get("domains", set()))
    domain = " / ".join(DOMAIN_LABELS.get(item, item) for item in domains) or "Research"
    module_match = re.search(r"([A-Za-z0-9_.-]+\.lean):\d+", page)
    if module_match:
        module = module_match.group(1)
    else:
        files = sorted(metadata.get("files", set()))
        module = Path(files[0]).name if files else "Modulregister"
    heading = re.search(r"<h1[^>]*>(.*?)</h1\s*>", page, re.DOTALL)
    heading_code = re.search(r"<code[^>]*>(.*?)</code\s*>", heading.group(1), re.DOTALL) if heading else None
    theorem = _text(heading_code.group(1) if heading_code else heading.group(1)) if heading else _text(output_path.stem)
    return f'''<nav class="breadcrumbs small" aria-label="Breadcrumb">
  <a href="{prefix}index.html">Overview</a><span aria-hidden="true">→</span>
  <a href="{prefix}proofs.html">Proofs</a><span aria-hidden="true">→</span>
  <a href="{prefix}proofs.html#domains">{html.escape(domain)}</a><span aria-hidden="true">→</span>
  <a href="{prefix}proof-atlas.html">{html.escape(module)}</a><span aria-hidden="true">→</span>
  <span aria-current="page">{html.escape(theorem)}</span>
</nav>'''


def _inline_scripts(page: str) -> list[str]:
    return re.findall(r"<script(?![^>]*\bsrc=)[^>]*>(.*?)</script\s*>", page, re.DOTALL)


_RAW_TEXT_RE = re.compile(
    r"<!--.*?-->|<(script|style|textarea|title)\b[^>]*>.*?</\1\s*>",
    re.DOTALL | re.IGNORECASE,
)


def _structural_html(page: str) -> str:
    """Mask comments/raw-text elements without changing offsets or newlines.

    HTML tag searches must not mistake JavaScript strings such as ``"</main>"``
    or commented examples for real document structure.
    """
    return _RAW_TEXT_RE.sub(
        lambda match: "".join(char if char in "\r\n" else " " for char in match.group(0)),
        page,
    )


def ensure_main_closed(page: str) -> str:
    """Normalize legacy missing ``</main>`` only at the explicit body close.

    Never split at an inline script: doing so could move later mathematical
    content behind the footer. Legacy inline calculators remain inside main.
    """
    structure = _structural_html(page)
    opening = re.search(r"<main(?:\s[^>]*)?>", structure)
    if not opening or re.search(r"</main\s*>", structure[opening.end():]):
        return page
    body_close = re.search(r"</body\s*>", structure[opening.end():], re.IGNORECASE)
    if not body_close:
        raise ValueError("unclosed main has no explicit body close")
    insert_at = opening.end() + body_close.start()
    return page[:insert_at] + "</main>\n" + page[insert_at:]


def _body_main(page: str) -> re.Match[str] | None:
    """Find an immediately adjacent body/main without deleting raw-text scripts."""
    structure = _structural_html(page)
    match = re.search(r"(<body(?:\s[^>]*)?>)(\s*)<main(?:\s[^>]*)?>", structure, re.DOTALL)
    if match and page[match.start(2):match.end(2)].strip():
        raise ValueError("body and main must be adjacent; refusing to delete an intervening script or element")
    return match


def migrate_html(page: str, root: Path, output_path: Path) -> str:
    """Apply the shared shell without altering mathematical payload or inline JS."""
    if "data-portal-shell=" in page:
        return page
    page = ensure_main_closed(page)
    root = root.resolve()
    output_path = output_path.resolve()
    relative = output_path.relative_to(root)
    if relative.parts[0] != "proofs" or relative.suffix != ".html":
        raise ValueError(f"proof shell output must be under proofs/: {relative}")
    prefix = "../" * (len(relative.parts) - 1)
    structure = _structural_html(page)
    original_main = re.search(r"<main(?:\s[^>]*)?>(.*?)</main\s*>", structure, re.DOTALL)
    body_main = _body_main(page)
    if not original_main or not body_main:
        raise ValueError(f"expected one body/main payload in {relative}")
    original_payload = page[original_main.start(1):original_main.end(1)]
    original_scripts = _inline_scripts(page)

    # Remove only superseded external proof assets and the one competing inline
    # design system. Authored inline calculators and mathematical styles stay.
    page = re.sub(r"[ \t]*<link\b[^>]*\bhref=\"[^\"]*/proof-page\.css(?:\?[^\"]*)?\"[^>]*>\s*", "", page)
    page = re.sub(r"[ \t]*<script\b[^>]*\bsrc=\"[^\"]*/proof-page\.js(?:\?[^\"]*)?\"[^>]*>\s*</script\s*>\s*", "", page)
    page = re.sub(r"<style>\s*:root\{color-scheme:light dark;.*?</style>\s*", "", page, count=1, flags=re.DOTALL)
    if page.count("</head>") != 1:
        raise ValueError(f"expected exactly one head close in {relative}")
    page = page.replace("</head>", head_assets(prefix) + "\n</head>", 1)

    body_main = _body_main(page)
    if not body_main:
        raise ValueError(f"body/main disappeared during head migration in {relative}")
    shell_main = (
        body_main.group(1) + "\n" + navigation(prefix) +
        f'\n<main id="main" class="page proof-detail" data-no-generated-explanation data-portal-shell="{SHELL_VERSION}">\n' +
        breadcrumb(root, output_path, page, prefix)
    )
    page = page[:body_main.start()] + shell_main + page[body_main.end():]
    structure = _structural_html(page)
    main_close = re.search(r"</main\s*>", structure)
    if not main_close:
        raise ValueError(f"main close disappeared in {relative}")
    page = page[:main_close.end()] + "\n" + footer(prefix) + page[main_close.end():]
    if not re.match(r"\s*<!doctype html>", page, re.IGNORECASE):
        page = "<!doctype html>\n" + page

    structure = _structural_html(page)
    migrated_main = re.search(r"<main(?:\s[^>]*)?>(.*?)</main\s*>", structure, re.DOTALL)
    migrated_payload = page[migrated_main.start(1):migrated_main.end(1)] if migrated_main else ""
    assert migrated_main and migrated_payload.endswith(original_payload), relative
    assert _inline_scripts(page) == original_scripts, relative
    assert page.count('class="site-nav"') == 1, relative
    assert page.count('class="breadcrumbs small"') == 1, relative
    assert page.count('<footer class="footer">') == 1, relative
    assert page.count('data-no-generated-explanation') == 1, relative
    return page
