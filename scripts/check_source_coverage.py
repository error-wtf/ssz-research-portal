#!/usr/bin/env python3
"""Regenerate the Proof Atlas in a fresh directory and compare source coverage.

The check is fail-closed: added/removed/changed Lean files or declarations,
and uncommitted source changes, produce exit status 1.  The JSON report is
written in either case.  Index coverage is explicitly not mathematical
curation and never changes a 14/14 quality flag.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import build_proof_atlas as atlas  # noqa: E402

COMPARE_FIELDS = (
    "name", "fullName", "kind", "private", "domain", "file", "line",
    "sha256", "fullSourceSha256", "signature", "status", "axioms",
    "axiomsEvidence", "hasDoc", "docScope", "deps",
)


def read_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def load_declarations(atlas_dir: Path) -> dict[str, dict]:
    result: dict[str, dict] = {}
    for path in sorted((atlas_dir / "domains").glob("*.json")):
        payload = read_json(path)
        for item in payload.get("items", []):
            did = item.get("id")
            if not did or did in result:
                raise ValueError(f"missing or duplicate declaration id in {path}: {did}")
            result[did] = item
    return result


def load_modules(atlas_dir: Path) -> dict[str, dict]:
    payload = read_json(atlas_dir / "modules.json")
    result: dict[str, dict] = {}
    for item in payload.get("modules", []):
        path = item.get("file")
        if not path or path in result:
            raise ValueError(f"missing or duplicate module path: {path}")
        result[path] = item
    return result


def declaration_summary(item: dict) -> dict:
    keys = ("id", "name", "fullName", "kind", "domain", "file", "line",
            "status", "sha256", "fullSourceSha256")
    return {key: item.get(key) for key in keys}


def compare_declarations(old: dict[str, dict], new: dict[str, dict]) -> dict:
    added_ids = sorted(new.keys() - old.keys())
    removed_ids = sorted(old.keys() - new.keys())
    changed = []
    for did in sorted(old.keys() & new.keys()):
        differences = {
            field: {"before": old[did].get(field), "after": new[did].get(field)}
            for field in COMPARE_FIELDS
            if old[did].get(field) != new[did].get(field)
        }
        if differences:
            changed.append({"id": did, "fields": differences})
    added = [declaration_summary(new[did]) for did in added_ids]
    added.sort(key=lambda item: (item["file"] or "", item["line"] or 0, item["id"] or ""))
    removed = [declaration_summary(old[did]) for did in removed_ids]
    removed.sort(key=lambda item: (item["file"] or "", item["line"] or 0, item["id"] or ""))
    return {
        "beforeCount": len(old),
        "afterCount": len(new),
        "addedCount": len(added),
        "removedCount": len(removed),
        "changedExistingCount": len(changed),
        "addedDeclarations": added,
        "removedDeclarations": removed,
        "changedExistingDeclarations": changed,
        "addedDeclarationIds": [item["id"] for item in added],
        "removedDeclarationIds": [item["id"] for item in removed],
        "addedTheoremLemmaIds": [item["id"] for item in added if item["kind"] in ("theorem", "lemma")],
        "removedTheoremLemmaIds": [item["id"] for item in removed if item["kind"] in ("theorem", "lemma")],
    }


def compare_modules(old: dict[str, dict], new: dict[str, dict], declarations: dict) -> dict:
    added_paths = sorted(new.keys() - old.keys())
    removed_paths = sorted(old.keys() - new.keys())
    changed_paths = []
    for path in sorted(old.keys() & new.keys()):
        fields = ("stem", "namespace", "domain", "status", "sha256", "fullSourceSha256", "declarations")
        differences = {
            field: {"before": old[path].get(field), "after": new[path].get(field)}
            for field in fields if old[path].get(field) != new[path].get(field)
        }
        if differences:
            changed_paths.append({"file": path, "fields": differences})
    added = []
    for path in added_paths:
        ids = [item["id"] for item in declarations["addedDeclarations"] if item["file"] == path]
        added.append({
            "file": path,
            "sha256": new[path].get("sha256"),
            "fullSourceSha256": new[path].get("fullSourceSha256"),
            "declarationCount": new[path].get("declarations"),
            "declarationIds": ids,
        })
    return {
        "beforeCount": len(old),
        "afterCount": len(new),
        "addedCount": len(added_paths),
        "removedCount": len(removed_paths),
        "changedExistingCount": len(changed_paths),
        "addedFiles": added,
        "removedFiles": removed_paths,
        "changedExistingFiles": changed_paths,
    }


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def source_worktree_clean(repo: Path) -> bool:
    roots = ["eigen", "forschung", "projekte", "docs/rh-green-v4", "docs/rh-green-v5", "docs/rh-green-v6", "docs/rh-green-v7"]
    tracked = subprocess.run(
        ["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", *roots],
        check=False,
    ).returncode == 0
    untracked = git(repo, "ls-files", "--others", "--exclude-standard", "--", *roots)
    return tracked and not untracked


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("BEWEISE_REPO", ROOT.parent / "beweise-repo")))
    parser.add_argument("--output", default="data/proof-atlas/source-coverage.json")
    parser.add_argument("--check", action="store_true",
                        help="run the fail-closed comparison without rewriting the report (for CI)")
    args = parser.parse_args()
    repo = args.repo.resolve()
    output = ROOT / args.output
    atlas_dir = ROOT / "data/proof-atlas"
    old_manifest = read_json(atlas_dir / "manifest.json")
    head = git(repo, "rev-parse", "HEAD")
    clean = source_worktree_clean(repo)

    with tempfile.TemporaryDirectory(prefix="proof-source-coverage-") as temporary:
        regenerated = Path(temporary) / "proof-atlas"
        atlas.BEWEISE = repo
        atlas.OUT = regenerated
        atlas.main()
        new_manifest = read_json(regenerated / "manifest.json")
        declarations = compare_declarations(load_declarations(atlas_dir), load_declarations(regenerated))
        modules = compare_modules(load_modules(atlas_dir), load_modules(regenerated), declarations)

    drift = bool(
        not clean
        or declarations["addedCount"] or declarations["removedCount"] or declarations["changedExistingCount"]
        or modules["addedCount"] or modules["removedCount"] or modules["changedExistingCount"]
    )
    report = {
        "schemaVersion": 1,
        "generatedAt": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "DRIFT" if drift else "CURRENT",
        "portalCommit": old_manifest.get("commit"),
        "sourceCommit": head,
        "regeneratedCommit": new_manifest.get("commit"),
        "sourceWorktreeClean": clean,
        "portalIndexed": old_manifest.get("indexed"),
        "regeneratedIndexed": new_manifest.get("indexed"),
        "modules": modules,
        "declarations": declarations,
        "scopeNote": (
            "Der Vergleich regeneriert den eigenen Lean-Bestand aus eigen/, forschung/, projekte/ "
            "sowie docs/rh-green-v4/, docs/rh-green-v5/, docs/rh-green-v6/ und docs/rh-green-v7/ "
            "in einem frischen Ausgabeverzeichnis. Commit- und URL-Felder werden bei bestehenden "
            "Deklarationen nicht als inhaltliche Änderung gewertet; Hashes, Zeilen, Typen, Status, "
            "Signaturen und Abhängigkeiten schon. Indexabdeckung ist keine individuelle mathematische "
            "Kuration und erfüllt keines der 14 Qualitätskriterien."
        ),
        "method": {
            "generator": "scripts/build_proof_atlas.py",
            "generatorSha256": sha256(ROOT / "scripts/build_proof_atlas.py"),
            "freshOutputDirectory": True,
            "comparedFields": list(COMPARE_FIELDS),
        },
    }
    if not args.check:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("SOURCE_COVERAGE", report["status"])
    print("LEAN_FILES", modules["beforeCount"], "->", modules["afterCount"])
    print("DECLARATIONS", declarations["beforeCount"], "->", declarations["afterCount"])
    print("ADDED_IDS", declarations["addedCount"], "REMOVED_IDS", declarations["removedCount"],
          "CHANGED_EXISTING", declarations["changedExistingCount"])
    print("REPORT", "not written (--check)" if args.check else output)
    return 1 if drift else 0


if __name__ == "__main__":
    sys.exit(main())
