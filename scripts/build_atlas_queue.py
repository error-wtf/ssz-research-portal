#!/usr/bin/env python3
"""
build_atlas_queue.py — Persistent 14-field completeness queue for every
Lean declaration indexed in data/proof-atlas/.

Produces:
  - data/proof-atlas/work-queue.json   (compact summary + per-domain counts + next actionable IDs)
  - data/proof-atlas/queue-items.json  (all declarations with exact 14 status booleans + sourceHash)

Honesty invariant:
  Never fakes 100% completion. Curated proof players / derivations are strictly
  distinguished from indexed declarations and syntactic reference graphs.
  Previously curated items are preserved across sync runs; if a declaration's
  file hash changes, `revision_current` is flipped to False (`stale`).
"""

from __future__ import annotations

import datetime as dt
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ATLAS_DIR = ROOT / "data" / "proof-atlas"
DOMAINS_DIR = ATLAS_DIR / "domains"
MANIFEST_PATH = ATLAS_DIR / "manifest.json"
OUT_ITEMS = ATLAS_DIR / "queue-items.json"
OUT_QUEUE = ATLAS_DIR / "work-queue.json"

# Curated Proof Players currently shipped in assets/js/proof-atlas.js
CURATED_PLAYER_NAMES = {
    "elemMellinClosed_ne_zero_of_re_ne_zero",
    "riemannHypothesis_of_elem_producer",
    "zetaJ_ne_zero_of_real_gt_neg_one_uncond",
    "elemT_laplace_eq_LSeries_mul_mellin",
    "elemW_laplace_eq_cpow_mul_mellin",
    "sagnac_diophantine_count",
    "diophantine_scale_iff_dvd_kMin",
    "betaOfRatio_mul",
    "finitePlateauTarget_of_gravity_cap_bound",
    "deficit_of_gravity_cap_bound",
}

STATUS_FIELDS = [
    "indexed",
    "detail_page",
    "type_verified",
    "explanation_present",
    "derivation_complete",
    "derivation_verified",
    "proof_player",
    "visualization",
    "source_linked",
    "deps_checked",
    "axioms_checked",
    "kernel_receipt",
    "revision_current",
    "publicly_reachable",
]

DOMAIN_TO_TRACK = {
    "rh": "A_RH",
    "ssz-core": "B_SSZ",
    "ssz-v26-v27": "B_SSZ",
    "ssz-versions": "B_SSZ",
    "ssz-m1": "C_M1",
    "mathverify": "D_OTHER",
    "other": "D_OTHER",
}


def load_previous_items() -> dict[str, dict]:
    if not OUT_ITEMS.exists():
        return {}
    try:
        data = json.loads(OUT_ITEMS.read_text(encoding="utf-8"))
        return {it["id"]: it for it in data.get("items", []) if "id" in it}
    except Exception:
        return {}


def main() -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    commit = manifest["commit"]
    prev = load_previous_items()

    modules_data = json.loads((ATLAS_DIR / "modules.json").read_text(encoding="utf-8"))
    mod_hashes = {}
    if isinstance(modules_data, dict):
        for m in modules_data.get("modules", []):
            mod_hashes[m.get("path", "")] = m.get("sha256", "")
    elif isinstance(modules_data, list):
        for m in modules_data:
            mod_hashes[m.get("path", "")] = m.get("sha256", "")

    items: list[dict] = []
    field_totals = {f: 0 for f in STATUS_FIELDS}
    track_counts: dict[str, dict[str, int]] = {}
    stale_ids: list[str] = []
    missing_explanation_ids: dict[str, list[str]] = {}
    open_gate_ids: list[str] = []

    for dom_file in sorted(DOMAINS_DIR.glob("*.json")):
        domain = dom_file.stem
        payload = json.loads(dom_file.read_text(encoding="utf-8"))
        decls = payload.get("items", payload if isinstance(payload, list) else [])
        for d in decls:
            did = d.get("id") or f"{d.get('file', '')}::{d.get('name', '')}"
            name = d.get("name", "")
            short_name = name.split(".")[-1]
            kind = d.get("kind", "")
            status = d.get("status", "INDEXED")
            fpath = d.get("file", "")
            fhash = d.get("sha256") or mod_hashes.get(fpath, "")
            has_doc = bool(d.get("hasDoc") or d.get("doc") or d.get("docFile"))
            has_sig = bool(d.get("signature") or d.get("sig") or d.get("type"))
            is_nanoda = status == "STRENG_NANODA"
            is_kernel = status in ("STRENG_NANODA", "KERNEL_AUDITED")
            is_curated = short_name in CURATED_PLAYER_NAMES or name in CURATED_PLAYER_NAMES
            old = prev.get(did)

            # Preserve curated flags without overwriting on regen; flag staleness if hash changed
            rev_ok = True
            if old and old.get("sourceHash") and fhash and old["sourceHash"] != fhash:
                rev_ok = False
                stale_ids.append(did)

            flags = {
                "indexed": True,
                "detail_page": True,  # deep-linked individual theorem view in proof-atlas.html#<id>
                "type_verified": bool(has_sig and is_kernel),
                "explanation_present": bool(has_doc or is_curated or (old and old["fields"].get("explanation_present"))),
                "derivation_complete": bool(is_curated or (old and old["fields"].get("derivation_complete"))),
                "derivation_verified": bool(old and old["fields"].get("derivation_verified")),
                "proof_player": bool(is_curated or (old and old["fields"].get("proof_player"))),
                "visualization": bool(is_curated or (old and old["fields"].get("visualization"))),
                "source_linked": bool(fpath),
                "deps_checked": False,  # honest: current graph uses syntactic references, not kernel export
                "axioms_checked": is_kernel,
                "kernel_receipt": is_nanoda,
                "revision_current": rev_ok,
                "publicly_reachable": True,
            }

            if status == "OPEN_GATE":
                open_gate_ids.append(did)

            complete = all(flags.values())
            for f in STATUS_FIELDS:
                if flags[f]:
                    field_totals[f] += 1

            track = DOMAIN_TO_TRACK.get(domain, "D_OTHER")
            tc = track_counts.setdefault(track, {"total": 0, "thm_lemma": 0, "complete": 0, "needs_player": 0, "needs_explanation": 0})
            tc["total"] += 1
            if kind in ("theorem", "lemma"):
                tc["thm_lemma"] += 1
            if complete:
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
                "file": fpath,
                "sourceHash": fhash,
                "complete": complete,
                "fields": flags,
            })

    total = len(items)
    summary = {
        "sourceCommit": commit,
        "generatedAt": dt.datetime.now(dt.timezone.utc).isoformat(),
        "totalDeclarations": total,
        "fullyComplete14of14": sum(1 for it in items if it["complete"]),
        "statusFields": STATUS_FIELDS,
        "fieldTotals": field_totals,
        "fieldRatios": {f: round(field_totals[f] / total, 4) if total else 0.0 for f in STATUS_FIELDS},
        "tracks": track_counts,
        "openGateCount": len(open_gate_ids),
        "openGateSampleIds": open_gate_ids[:30],
        "staleCount": len(stale_ids),
        "staleIds": stale_ids[:50],
        "nextMissingExplanationIds": missing_explanation_ids,
        "honestyNote": (
            "deps_checked is honestly False until exact Lean kernel constant-dependency exports replace "
            "syntactic reference scanning. No declaration is marked 14/14 complete unless every field is True."
        ),
    }

    OUT_ITEMS.write_text(json.dumps({"commit": commit, "count": total, "items": items}, ensure_ascii=False), encoding="utf-8")
    OUT_QUEUE.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"ATLAS_QUEUE_BUILT commit={commit[:7]} total={total} "
        f"full_14_of_14={summary['fullyComplete14of14']} "
        f"explained={field_totals['explanation_present']} "
        f"players={field_totals['proof_player']} "
        f"axioms={field_totals['axioms_checked']} "
        f"stale={len(stale_ids)}"
    )


if __name__ == "__main__":
    main()
