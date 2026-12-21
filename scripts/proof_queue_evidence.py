#!/usr/bin/env python3
"""Evidence rules for the Proof Atlas 14-field queue.

Boolean flags are kept for UI compatibility.  Every flag also receives a
``fieldEvidence`` basis.  Generic source scraping, module-level documentation,
keyword visualization suggestions and intended deployments never satisfy the
corresponding completeness field.

Fail-closed hash rules:
  - A declaration without a nonempty, well-formed source hash is never
    ``source_linked`` and can never make a curation record ``current``.
  - When the declaration carries a ``fullSourceSha256`` (64 hex), a curation
    record is current only if its own ``fullSourceSha256`` is identical
    (end-to-end binding), not merely a matching 16-char prefix.
  - ``publicEvidence.sourceHash`` must be a nonempty hex hash equal to the
    declaration hash, ``contentSha256`` must be a well-formed 64-hex digest
    equal to the curated page hash, and ``checkedAt`` must parse as ISO-8601.

``kernel_receipt`` is declaration-specific: it accepts a matching kernel
export or declaration-specific compile-log evidence (``axiomsEvidence ==
"compile-log"``), never a module-inherited replay status.
"""
from __future__ import annotations

import hashlib
import json
import re
from datetime import datetime
from pathlib import Path
from typing import Any

STATUS_FIELDS = [
    "indexed", "detail_page", "type_verified", "explanation_present",
    "derivation_complete", "derivation_verified", "proof_player",
    "visualization", "source_linked", "deps_checked", "axioms_checked",
    "kernel_receipt", "revision_current", "publicly_reachable",
]
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"


def domain_declarations(payload: object) -> list[dict[str, Any]]:
    """Accept dict-shaped and bare list-shaped domain payloads safely."""
    if isinstance(payload, list):
        return [entry for entry in payload if isinstance(entry, dict)]
    if isinstance(payload, dict):
        items = payload.get("items", [])
        return items if isinstance(items, list) else []
    return []


_HEX_RE = re.compile(r"^[0-9a-fA-F]+$")
_FULL_SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")


def is_hex_hash(value: Any) -> bool:
    """Nonempty hexadecimal hash string (any length)."""
    return isinstance(value, str) and bool(value) and bool(_HEX_RE.match(value))


def is_full_sha256(value: Any) -> bool:
    """Well-formed 64-hex SHA-256 digest."""
    return isinstance(value, str) and bool(_FULL_SHA256_RE.match(value))


def is_iso8601_timestamp(value: Any) -> bool:
    """True only for strings that parse as an ISO-8601 date/time."""
    if not isinstance(value, str) or not value.strip():
        return False
    text = value.strip()
    if text.endswith(("Z", "z")):
        text = text[:-1] + "+00:00"
    try:
        datetime.fromisoformat(text)
    except ValueError:
        return False
    return True


def declaration_hashes(declaration: dict[str, Any]) -> tuple[str, str, bool]:
    """Return ``(prefix_hash, full_hash, ok)`` for a declaration.

    Fails closed: an empty/malformed prefix hash, or a present but malformed
    full hash (not 64 hex, or not starting with the prefix), yields ok=False.
    """
    prefix = declaration.get("sha256") or ""
    full = declaration.get("fullSourceSha256") or ""
    if not is_hex_hash(prefix):
        return prefix, full, False
    if full:
        if not is_full_sha256(full) or not full.startswith(prefix):
            return prefix, full, False
    return prefix, full, True


def curation_is_current(declaration: dict[str, Any], curation: dict[str, Any] | None) -> bool:
    """True only when a curation record is bound to the declaration's current hash.

    Empty or malformed hashes on either side always yield False (fail closed).
    When the declaration stores a full SHA-256, the record must carry the
    identical full digest; a matching 16-char prefix alone is not enough.
    """
    if not curation:
        return False
    prefix, full, ok = declaration_hashes(declaration)
    if not ok:
        return False
    record_prefix = curation.get("sourceHash") or ""
    record_full = curation.get("fullSourceSha256") or ""
    if not is_hex_hash(record_prefix) or record_prefix != prefix:
        return False
    if full:
        # End-to-end binding against the retained full declaration hash.
        return is_full_sha256(record_full) and record_full == full
    # No full hash stored on the declaration: prefix binding is accepted only
    # when the record's full hash is absent or well-formed and consistent.
    if record_full:
        return is_full_sha256(record_full) and record_full.startswith(record_prefix)
    return True


def load_curation(root: Path) -> dict[str, dict[str, Any]]:
    """Load explicit, per-declaration curation records; fail on invalid JSON."""
    directory = root / "data" / "proof-atlas" / "curation"
    records: dict[str, dict[str, Any]] = {}
    if not directory.exists():
        return records
    for path in sorted(directory.glob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        did = record.get("id")
        if not did:
            raise ValueError(f"curation record without id: {path}")
        if did in records:
            raise ValueError(f"duplicate curation id {did}: {path}")
        record["__recordPath"] = path.relative_to(root).as_posix()
        records[did] = record
    return records


def evidence_file(root: Path, evidence: Any) -> dict[str, Any] | None:
    """Return a hash for an existing local file and optional HTML anchor.

    ``evidence`` is either a relative path or ``{path, anchor?}``.  Absolute
    paths, parent traversal, missing files and missing anchors are rejected.
    """
    if isinstance(evidence, str):
        rel, anchor = evidence, None
    elif isinstance(evidence, dict):
        rel, anchor = evidence.get("path"), evidence.get("anchor")
    else:
        return None
    if not rel or not isinstance(rel, str):
        return None
    rel_path = Path(rel)
    if rel_path.is_absolute() or ".." in rel_path.parts:
        return None
    root_resolved = root.resolve()
    path = (root / rel_path).resolve()
    try:
        path.relative_to(root_resolved)
    except ValueError:
        return None
    if not path.is_file():
        return None
    data = path.read_bytes()
    if anchor:
        text = data.decode("utf-8", errors="replace")
        if f'id="{anchor}"' not in text and f"id='{anchor}'" not in text:
            return None
    return {
        "path": rel_path.as_posix(),
        "anchor": anchor,
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def _basis(ok: bool, present: str, missing: str = "missing") -> str:
    return present if ok else missing


def evaluate_item(
    root: Path,
    declaration: dict[str, Any],
    curation: dict[str, Any] | None,
    kernel_record: dict[str, Any] | None,
) -> dict[str, Any]:
    """Compute the 14 flags solely from declaration-level evidence."""
    did = declaration.get("id", "")
    source_hash, _full_hash, hash_ok = declaration_hashes(declaration)
    current = curation_is_current(declaration, curation)

    detail = evidence_file(root, curation.get("detailPage")) if current and curation else None
    player = evidence_file(root, curation.get("proofPlayer")) if current and curation else None
    visualization = evidence_file(root, curation.get("visualization")) if current and curation else None

    explanation = bool(
        current and curation and isinstance(curation.get("explanation"), str)
        and curation["explanation"].strip()
    )
    derivation_raw = curation.get("derivation") if current and curation else None
    derivation = bool(
        isinstance(derivation_raw, list) and derivation_raw
        and all(isinstance(step, str) and step.strip() for step in derivation_raw)
    )

    review = curation.get("review") if current and curation else None
    review = review if isinstance(review, dict) else {}
    review_file = evidence_file(root, review.get("evidence"))
    derivation_verified = bool(
        derivation and curation.get("derivationVerified") is True
        and review.get("status") == "verified"
        and isinstance(review.get("reviewer"), str) and review["reviewer"].strip()
        and review_file
    )

    public = False
    public_evidence = curation.get("publicEvidence") if current and curation else None
    if detail and isinstance(public_evidence, dict):
        public = bool(
            public_evidence.get("httpStatus") == 200
            and isinstance(public_evidence.get("url"), str)
            and public_evidence["url"].startswith(PUBLIC_PREFIX)
            and is_iso8601_timestamp(public_evidence.get("checkedAt"))
            and is_full_sha256(public_evidence.get("contentSha256"))
            and public_evidence.get("contentSha256") == detail["sha256"]
            and is_hex_hash(public_evidence.get("sourceHash"))
            and public_evidence.get("sourceHash") == source_hash
        )

    has_kernel = kernel_record is not None
    elaborated_type = bool(kernel_record and kernel_record.get("elaboratedType"))
    # Declaration-specific compile-log evidence only; module-inherited replay
    # status (STRENG_NANODA) never satisfies kernel_receipt or axioms_checked.
    compile_log_axioms = declaration.get("axiomsEvidence") == "compile-log"
    kernel_receipt = has_kernel or compile_log_axioms
    source_linked = bool(
        declaration.get("file") and declaration.get("url") and hash_ok
    )
    # With no curation record there is no current revision to certify.  This
    # field still remains mandatory for 14/14 completion.
    revision_current = bool(curation and current)

    flags = {
        "indexed": True,
        "detail_page": detail is not None,
        "type_verified": elaborated_type,
        "explanation_present": explanation,
        "derivation_complete": derivation,
        "derivation_verified": derivation_verified,
        "proof_player": player is not None,
        "visualization": visualization is not None,
        "source_linked": source_linked,
        "deps_checked": has_kernel,
        "axioms_checked": has_kernel or compile_log_axioms,
        "kernel_receipt": kernel_receipt,
        "revision_current": revision_current,
        "publicly_reachable": public,
    }
    evidence = {
        "indexed": _basis(True, "source-index"),
        "detail_page": _basis(flags["detail_page"], "curated-file", "no-individual-page"),
        "type_verified": _basis(elaborated_type, "kernel-export", "no-elaborated-type"),
        "explanation_present": _basis(explanation, "curated-file", "no-declaration-explanation"),
        "derivation_complete": _basis(derivation, "curated-file", "no-declaration-derivation"),
        "derivation_verified": _basis(derivation_verified, "independent-review", "not-independently-reviewed"),
        "proof_player": _basis(flags["proof_player"], "curated-file", "source-stepper-not-curated"),
        "visualization": _basis(flags["visualization"], "curated-file", "suggestion-not-individual"),
        "source_linked": _basis(source_linked, "source-index", "missing-source-hash"),
        "deps_checked": _basis(has_kernel, "kernel-export", "no-kernel-export"),
        "axioms_checked": _basis(
            flags["axioms_checked"],
            "kernel-export" if has_kernel else "compile-log",
            "no-declaration-axiom-audit",
        ),
        "kernel_receipt": _basis(
            flags["kernel_receipt"],
            "kernel-export" if has_kernel else "compile-log",
            "no-kernel-receipt",
        ),
        "revision_current": _basis(
            revision_current,
            "source-hash",
            "stale-curation" if curation else "no-curation",
        ),
        "publicly_reachable": _basis(public, "http-check", "no-http-evidence"),
    }

    actions: list[str] = []
    if curation and not current:
        actions.append("recurate_source_revision")
    if not has_kernel:
        actions.append("lean_kernel_export")
    if not elaborated_type and has_kernel:
        actions.append("elaborated_type_export")
    if not flags["axioms_checked"]:
        actions.append("declaration_axiom_audit")
    if not flags["kernel_receipt"]:
        actions.append("lean_or_nanoda_replay")
    curation_fields = (
        "detail_page", "explanation_present", "derivation_complete",
        "proof_player", "visualization",
    )
    if any(not flags[field] for field in curation_fields):
        actions.append("mathematical_curation")
    if derivation and not derivation_verified:
        actions.append("independent_derivation_review")
    if detail and not public:
        actions.append("deploy_and_http_verify")

    return {
        "id": did,
        "flags": flags,
        "fieldEvidence": evidence,
        "complete": all(flags[field] for field in STATUS_FIELDS),
        "nextActions": list(dict.fromkeys(actions)),
        "curationCurrent": current,
        "detailSha256": detail["sha256"] if detail else None,
    }
