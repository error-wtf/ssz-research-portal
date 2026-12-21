#!/usr/bin/env python3
"""Build the persistent Proof Atlas queue from declaration-level evidence.

This pass runs before kernel ingestion.  It never carries forward generic
placeholder flags: only explicit records in data/proof-atlas/curation/ can
satisfy mathematical curation fields.  ingest_kernel_and_run_worker.py repeats
the same evaluation with genuine Lean kernel exports.
"""
from __future__ import annotations

import datetime as dt
import json
from collections import Counter
from pathlib import Path

from proof_queue_evidence import STATUS_FIELDS, domain_declarations, evaluate_item, load_curation

ROOT = Path(__file__).resolve().parent.parent
ATLAS_DIR = ROOT / "data" / "proof-atlas"
DOMAINS_DIR = ATLAS_DIR / "domains"
MANIFEST_PATH = ATLAS_DIR / "manifest.json"
OUT_ITEMS = ATLAS_DIR / "queue-items.json"
OUT_QUEUE = ATLAS_DIR / "work-queue.json"

DOMAIN_TO_TRACK = {
    "rh": "A_RH",
    "ssz-core": "B_SSZ",
    "ssz-v26-v27": "B_SSZ",
    "ssz-versions": "B_SSZ",
    "ssz-m1": "C_M1",
    "mathverify": "D_OTHER",
    "other": "D_OTHER",
}


def module_hash_tables(modules_data: object) -> tuple[dict[str, str], dict[str, str]]:
    """Map module file -> (16-char prefix hash, full SHA-256) from modules.json,
    accepting both dict-shaped and list-shaped payloads."""
    rows = modules_data.get("modules", []) if isinstance(modules_data, dict) else modules_data
    if not isinstance(rows, list):
        rows = []
    prefix_hashes: dict[str, str] = {}
    full_hashes: dict[str, str] = {}
    for module in rows:
        if not isinstance(module, dict):
            continue
        file_key = module.get("file") or module.get("path") or ""
        if not file_key:
            continue
        prefix_hashes[file_key] = module.get("sha256", "")
        full_hashes[file_key] = module.get("fullSourceSha256", "")
    return prefix_hashes, full_hashes


def main() -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    commit = manifest["commit"]
    curation = load_curation(ROOT)

    modules_data = json.loads((ATLAS_DIR / "modules.json").read_text(encoding="utf-8"))
    mod_hashes, mod_full_hashes = module_hash_tables(modules_data)

    items: list[dict] = []
    field_totals = {field: 0 for field in STATUS_FIELDS}
    track_counts: dict[str, dict[str, int]] = {}
    stale_ids: list[str] = []
    missing_explanation_ids: dict[str, list[str]] = {}
    open_gate_ids: list[str] = []
    action_counts: Counter[str] = Counter()

    for dom_file in sorted(DOMAINS_DIR.glob("*.json")):
        domain = dom_file.stem
        payload = json.loads(dom_file.read_text(encoding="utf-8"))
        declarations = domain_declarations(payload)
        for declaration in declarations:
            did = declaration.get("id") or f"{declaration.get('file', '')}::{declaration.get('name', '')}"
            declaration["id"] = did
            declaration["sha256"] = declaration.get("sha256") or mod_hashes.get(declaration.get("file", ""), "")
            declaration["fullSourceSha256"] = (
                declaration.get("fullSourceSha256")
                or mod_full_hashes.get(declaration.get("file", ""), "")
            )
            evaluation = evaluate_item(ROOT, declaration, curation.get(did), None)
            flags = evaluation["flags"]
            name = declaration.get("name", "")
            kind = declaration.get("kind", "")
            status = declaration.get("status", "INDEXED")
            track = DOMAIN_TO_TRACK.get(domain, "D_OTHER")

            if status == "OPEN_GATE":
                open_gate_ids.append(did)
            if did in curation and not evaluation["curationCurrent"]:
                stale_ids.append(did)
            for action in evaluation["nextActions"]:
                action_counts[action] += 1
            for field in STATUS_FIELDS:
                if flags[field]:
                    field_totals[field] += 1

            tc = track_counts.setdefault(track, {
                "total": 0, "thm_lemma": 0, "complete": 0,
                "needs_player": 0, "needs_explanation": 0,
            })
            tc["total"] += 1
            if kind in ("theorem", "lemma"):
                tc["thm_lemma"] += 1
            if evaluation["complete"]:
                tc["complete"] += 1
            if not flags["proof_player"] and kind in ("theorem", "lemma"):
                tc["needs_player"] += 1
            if not flags["explanation_present"] and kind in ("theorem", "lemma"):
                tc["needs_explanation"] += 1
                bucket = missing_explanation_ids.setdefault(domain, [])
                if len(bucket) < 25:
                    bucket.append(did)

            items.append({
                "id": did,
                "name": name,
                "kind": kind,
                "domain": domain,
                "track": track,
                "status": status,
                "file": declaration.get("file", ""),
                "sourceHash": declaration.get("sha256", ""),
                "complete": evaluation["complete"],
                "fields": flags,
                "fieldEvidence": evaluation["fieldEvidence"],
                "nextActions": evaluation["nextActions"],
            })

    total = len(items)
    summary = {
        "sourceCommit": commit,
        "generatedAt": dt.datetime.now(dt.timezone.utc).isoformat(),
        "totalDeclarations": total,
        "fullyComplete14of14": sum(1 for item in items if item["complete"]),
        "statusFields": STATUS_FIELDS,
        "fieldTotals": field_totals,
        "fieldRatios": {field: round(field_totals[field] / total, 4) if total else 0.0 for field in STATUS_FIELDS},
        "tracks": track_counts,
        "openGateCount": len(open_gate_ids),
        "openGateSampleIds": open_gate_ids[:30],
        "staleCount": len(stale_ids),
        "staleIds": stale_ids[:50],
        "nextMissingExplanationIds": missing_explanation_ids,
        "nextActionCounts": dict(sorted(action_counts.items())),
        "curationRecords": len(curation),
        "honestyNote": (
            "Nur deklarationsbezogene Evidenz zählt. Modul-Doku, generische UI-Templates, "
            "Quelltext-Stepping, Keyword-Visualisierungen und beabsichtigte Deployments "
            "erfüllen keine mathematischen Kurationsfelder. Legacy-Player bleiben sichtbar, "
            "bis sie durch versionierte Kurationsdatensätze migriert sind."
        ),
    }

    OUT_ITEMS.write_text(json.dumps({"commit": commit, "count": total, "items": items}, ensure_ascii=False), encoding="utf-8")
    OUT_QUEUE.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"ATLAS_QUEUE_BUILT commit={commit[:7]} total={total} "
        f"full_14_of_14={summary['fullyComplete14of14']} "
        f"explained={field_totals['explanation_present']} "
        f"curated_players={field_totals['proof_player']} "
        f"axioms={field_totals['axioms_checked']} stale={len(stale_ids)}"
    )


if __name__ == "__main__":
    main()
