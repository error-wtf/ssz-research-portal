#!/usr/bin/env python3
"""Migrate every individual proof page to the shared native portal shell."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

from portal_shell import SHELL_VERSION, _structural_html, ensure_main_closed, migrate_html

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "data/proof-atlas/qa/portal-shell-migration/pre-migration"


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify idempotence without rewriting pages")
    parser.add_argument("--from-baseline", action="store_true", help="regenerate from the hash-pinned pre-migration HTML, not from already shelled pages")
    parser.add_argument("--report", type=Path, default=ROOT / "data/proof-atlas/qa/portal-shell-migration/report.json")
    args = parser.parse_args()
    if args.from_baseline and args.check:
        parser.error("--from-baseline and --check are mutually exclusive")
    baseline_rows = {}
    if args.from_baseline:
        baseline = json.loads((BASELINE / "baseline.json").read_text(encoding="utf-8"))
        baseline_rows = {row["path"]: row for row in baseline["pages"]}
    rows = []
    for path in sorted((ROOT / "proofs").rglob("*.html")):
        relative = path.relative_to(ROOT).as_posix()
        before = path.read_bytes()
        source = BASELINE / relative if args.from_baseline else path
        source_bytes = source.read_bytes()
        if args.from_baseline:
            assert relative in baseline_rows, path
            assert sha_bytes(source_bytes) == baseline_rows[relative]["sha256"], f"baseline hash mismatch: {path}"
        before_text = source_bytes.decode("utf-8")
        original_had_main_close = bool(re.search(r"</main\s*>", _structural_html(before_text)))
        normalized_before = ensure_main_closed(before_text)
        original_structure = _structural_html(normalized_before)
        original_main = re.search(r"<main(?:\s[^>]*)?>(.*?)</main\s*>", original_structure, re.DOTALL)
        assert original_main, path
        original_payload = normalized_before[original_main.start(1):original_main.end(1)].encode("utf-8")
        after_text = migrate_html(before_text, ROOT, path)
        after = after_text.encode("utf-8")
        migrated_structure = _structural_html(after_text)
        migrated_main = re.search(r"<main(?:\s[^>]*)?>(.*?)</main\s*>", migrated_structure, re.DOTALL)
        migrated_payload = after_text[migrated_main.start(1):migrated_main.end(1)] if migrated_main else ""
        assert migrated_main and migrated_payload.endswith(original_payload.decode("utf-8")), path
        if not args.check and after != before:
            path.write_bytes(after)
        elif args.check:
            assert after == before, f"non-idempotent or unmigrated page: {path}"
        rows.append({
            "path": relative,
            "previousSha256": sha_bytes(before),
            "sourceSha256": sha_bytes(source_bytes),
            "sha256": sha_bytes(after),
            "bytes": len(after),
            "originalMainPayloadSha256": sha_bytes(original_payload),
            "mainPayloadPreservedByteForByte": True,
            "mainClosureNormalized": not original_had_main_close,
            "shellPresent": f'data-portal-shell="{SHELL_VERSION}"' in after_text,
            "sharedNavigation": after_text.count('class="site-nav"') == 1,
            "sharedFooter": after_text.count('<footer class="footer">') == 1,
            "breadcrumb": after_text.count('class="breadcrumbs small"') == 1,
            "noGeneratedExplanation": after_text.count("data-no-generated-explanation") == 1,
        })
    ok = all(
        row["shellPresent"] and row["sharedNavigation"] and row["sharedFooter"]
        and row["breadcrumb"] and row["noGeneratedExplanation"]
        and row["mainPayloadPreservedByteForByte"]
        for row in rows
    )
    report = {
        "schemaVersion": 1,
        "mode": "check" if args.check else ("baseline-regeneration" if args.from_baseline else "migration"),
        "ok": ok,
        "shellVersion": SHELL_VERSION,
        "pageCount": len(rows),
        "mainClosureNormalizedCount": sum(row["mainClosureNormalized"] for row in rows),
        "pages": rows,
        "scope": "Native shell migration only. Byte-preserved mathematical payload and inline calculators do not constitute a new mathematical review or public deployment evidence.",
        "inputs": {
            "portalShellSha256": sha_bytes((ROOT / "scripts/portal_shell.py").read_bytes()),
            "migrationScriptSha256": sha_bytes(Path(__file__).read_bytes()),
            "baselineManifestSha256": sha_bytes((BASELINE / "baseline.json").read_bytes()) if args.from_baseline else None,
        },
    }
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": ok, "mode": report["mode"], "pages": len(rows), "report": str(args.report)}, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
