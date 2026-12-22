#!/usr/bin/env python3
"""Require every proof-page builder to regenerate byte-identical shelled HTML."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data/proof-atlas/qa/portal-shell-builders"
BASELINE_BUILDER_COUNT = 12
ADDED_BUILDERS = frozenset({"build_rh_exp_bound_small_page.py", "build_rh_energy_reduction_page.py", "build_rh_weighted_split_page.py", "build_e067b2a3radial_a4_page.py"})


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    rows = []
    for builder in sorted((ROOT / "scripts").glob("build_*page.py")):
        text = builder.read_text(encoding="utf-8")
        if "proof-page.css" not in text:
            continue
        match = re.search(r"^OUT = (?:ROOT|PORTAL) / [\"']([^\"']+)[\"']", text, re.MULTILINE)
        assert match, builder
        relative = match.group(1)
        page = ROOT / relative
        before = page.read_bytes()
        try:
            result = subprocess.run([sys.executable, "-B", str(builder)], cwd=ROOT, capture_output=True, text=True, timeout=150)
            after = page.read_bytes()
            ok = result.returncode == 0 and after == before
            restored = False
            if not ok:
                page.write_bytes(before)
                restored = True
            row = {
                "builder": builder.relative_to(ROOT).as_posix(),
                "page": relative,
                "ok": ok,
                "exitCode": result.returncode,
                "beforeSha256": sha(before),
                "afterSha256": sha(after),
                "byteIdentical": after == before,
                "restoredAfterFailure": restored,
                "stderrTail": result.stderr[-1000:],
            }
        except Exception as error:
            page.write_bytes(before)
            row = {"builder": builder.relative_to(ROOT).as_posix(), "page": relative, "ok": False, "error": str(error), "restoredAfterFailure": True}
        rows.append(row)
        print(f"BUILDER {row['builder']} ok={row['ok']}", flush=True)
    builder_names = {Path(row["builder"]).name for row in rows}
    expected_count = BASELINE_BUILDER_COUNT + len(ADDED_BUILDERS)
    report = {
        "schemaVersion": 1,
        "ok": len(rows) == expected_count and ADDED_BUILDERS.issubset(builder_names) and all(row["ok"] for row in rows),
        "builderCount": len(rows),
        "baselineBuilderCount": BASELINE_BUILDER_COUNT,
        "addedBuilders": sorted(ADDED_BUILDERS),
        "expectedBuilderCount": expected_count,
        "builders": rows,
        "scope": "Byte-identical regeneration with the native shell; mathematical builder assertions must also pass. No public deployment claim. The 12-builder baseline is preserved and explicit additions are listed separately.",
    }
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "builders": len(rows)}, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
