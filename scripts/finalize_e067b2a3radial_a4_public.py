#!/usr/bin/env python3
"""Fail-closed C2 public finalization for a4-d8afd8733f.

Requires the existing C1 publicEvidence registration, actual canonical public
post/repeat declaration QA, public shell/library/atlas reports and byte-identical
public post/repeat reports. Mathematical review remains LOCAL_L0; no Nanoda,
external review, theorem derivation or RH/M1/T09/SSZ closure is claimed.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a4-d8afd8733f"
PAGE_REL = "proofs/e067b2a3radial-a4.html"
PAGE_SHA = "0ac9d53642526ad82d0f55346aae26c967e5b13160a43dae9fe98b3b924024be"
PUBLIC_BASE = "https://error-wtf.github.io/ssz-research-portal"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
PRE_REL = "data/proof-atlas/qa/e067b2a3radial-a4-public-c1-pre/report.json"
REG_REL = "data/proof-atlas/qa/e067b2a3radial-a4-public-c1-pre/registration.json"
POST_REL = "data/proof-atlas/qa/e067b2a3radial-a4-public-c2-post/report.json"
REPEAT_REL = "data/proof-atlas/qa/e067b2a3radial-a4-public-c2-repeat/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-public-a4/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-public-a4/report.json"
ATLAS_REL = "data/proof-atlas/qa/e067b2a3radial-a4-public-atlas/report.json"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def artifact(rel: str) -> dict[str, str]:
    return {"path": rel, "sha256": sha(ROOT / rel)}


def load_report(rel: str, expected_unit: bool = True) -> dict:
    report = json.loads((ROOT / rel).read_text(encoding="utf-8"))
    require(report.get("ok") is True, f"report not ok: {rel}")
    require(report.get("base") == PUBLIC_BASE, f"report not canonical public: {rel}")
    if expected_unit:
        require(report.get("unit") == UNIT, f"wrong report unit: {rel}")
    return report


def main() -> int:
    require(sha(ROOT / PAGE_REL) == PAGE_SHA, "local page changed")
    curation_path = ROOT / CURATION_REL
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    public = curation.get("publicEvidence")
    require(isinstance(public, dict), "C1 publicEvidence is missing")
    require(public.get("contentSha256") == PAGE_SHA and public.get("httpStatus") == 200, "C1 public evidence stale")
    require(public.get("url") == PUBLIC_BASE + "/" + PAGE_REL, "wrong public URL")
    require(public.get("contentVerified") == "public-bytes-byte-identical-to-local", "C1 byte identity missing")

    pre = load_report(PRE_REL)
    post = load_report(POST_REL)
    repeat = load_report(REPEAT_REL)
    for label, report in (("pre", pre), ("post", post), ("repeat", repeat)):
        require(report.get("passed") == report.get("total") == 323, f"{label} not 323/323")
        require(report.get("pageSha256") == PAGE_SHA, f"{label} page hash stale")
        require(not report.get("consoleErrors") and not report.get("pageErrors") and not report.get("responseErrors"), f"{label} browser errors")
    require((ROOT / POST_REL).read_bytes() == (ROOT / REPEAT_REL).read_bytes(), "public post/repeat reports are not byte-identical")
    registration = json.loads((ROOT / REG_REL).read_text(encoding="utf-8"))
    require(registration.get("ok") and registration.get("unit") == UNIT, "C1 registration invalid")
    require(registration.get("portalCommit") == public.get("portalCommit"), "registration/content commit mismatch")
    require(registration.get("pageSha256") == PAGE_SHA and registration.get("browserCheckCount") == 323, "registration page/QA mismatch")

    shell = load_report(SHELL_REL, expected_unit=False)
    require(shell.get("pageCount") == shell.get("passedPageCount") == 41, "public shell not 41/41")
    require(shell.get("checkCount") == 1144 and shell.get("uniqueLocalLinksChecked") == 435 and not shell.get("failedLinks"), "public shell counts/links mismatch")
    library = load_report(LIBRARY_REL, expected_unit=False)
    summary = library["summary"]
    require(summary.get("curationRecords") == 45 and summary.get("curatedHtmlPages") == 41 and summary.get("declarations") == 6909, "public library counts mismatch")
    pagination = summary["pagination"]
    require(pagination.get("rowsCollected") == 6909 and pagination.get("pagesVisited") == 70 and pagination.get("missing") == pagination.get("extra") == 0, "public pagination incomplete")
    sample_errors = library.get("samplePageErrors", [])
    require(len(sample_errors) == 9, "known public sample-error baseline changed")
    require(all(any(site in entry for site in ("theory.html", "metric.html", "evidence.html")) and PAGE_REL not in entry for entry in sample_errors), "new sample page error")
    atlas = load_report(ATLAS_REL)
    require(atlas.get("passed") == atlas.get("total") == 10, "public atlas not 10/10")

    now = datetime.now(timezone.utc).isoformat()
    curation["publicQaEvidence"].update({
        "post": {"mode": "public-c2-post", "path": POST_REL, "sha256": sha(ROOT / POST_REL), "passed": 323, "total": 323, "pageSha256": PAGE_SHA},
        "repeat": {"mode": "public-c2-repeat-byte-identical-to-post", "path": REPEAT_REL, "sha256": sha(ROOT / REPEAT_REL), "passed": 323, "total": 323, "pageSha256": PAGE_SHA},
        "publicShell": {"mode": "public-c2-shell", "path": SHELL_REL, "sha256": sha(ROOT / SHELL_REL), "pages": 41, "checks": 1144, "links": 435, "failedLinks": 0},
        "publicLibrary": {"mode": "public-c2-library", "path": LIBRARY_REL, "sha256": sha(ROOT / LIBRARY_REL), "checks": 210,
                          "curationRecords": 45, "curatedHtmlPages": 41, "rowsCollected": 6909, "pagesVisited": 70,
                          "knownSampleErrorsCount": 9, "knownSampleErrorsScope": "theory/metric/evidence only; open maintenance, no new a4 regression"},
        "atlasDeepLink": {"mode": "public-c2-atlas", "path": ATLAS_REL, "sha256": sha(ROOT / ATLAS_REL), "passed": 10, "total": 10},
        "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
    })
    updates = {
        "publicly_reachable": ("PASS_PUBLIC_C1_BYTE_IDENTICAL", "Canonical public URL, C1 deployment metadata and byte identity", REG_REL, sha(ROOT / REG_REL)),
        "public_content_verified": ("PASS_PUBLIC_C2", "Public post/repeat Chromium interactions, byte-identical reports", POST_REL, sha(ROOT / POST_REL)),
        "public_library_verified": ("PASS_PUBLIC_C2", "Public pagination, all 6.909 rows, 45 records/41 pages", LIBRARY_REL, sha(ROOT / LIBRARY_REL)),
        "atlas_deep_link_verified": ("PASS_PUBLIC_C2", "Public Proofs → Atlas → individual page and interaction", ATLAS_REL, sha(ROOT / ATLAS_REL)),
        "portal_shell_verified": ("PASS_PUBLIC_C2", "Public native shell 41/41, 1.144 checks, 435 links", SHELL_REL, sha(ROOT / SHELL_REL)),
        "navigation_verified": ("PASS_PUBLIC_C2", "Public navigation/breadcrumbs/theme/mobile", SHELL_REL, sha(ROOT / SHELL_REL)),
    }
    for key, (result, procedure, path, content_sha) in updates.items():
        curation["qualityEvidence"][key] = {"checkedAt": now, "checker": "Coordinator public fetch + Chromium QA",
                                            "contentSha256": content_sha, "error": None, "evidencePath": path,
                                            "procedure": procedure, "result": result, "sourceRevision": curation["sourceCommit"]}
    curation["publicVerificationScope"] = (
        "PUBLIC_COORDINATOR_C2: tatsächliche öffentliche Bytes und Chromium-Interaktionen; C1 publicEvidence bindet weiterhin die geprüfte Content-Revision. "
        "Post/Repeat 323/323 byte-identisch, Shell 41/41, Bibliothek 210/210 und Atlas 10/10. Mathematischer Reviewstatus bleibt LOCAL_L0; "
        "Nanoda, Gesamt-Repository-Build und externe Drittprüfung bleiben NOT_RUN. Neun bekannte Bestands-samplePageErrors bleiben offener Wartungsbedarf."
    )
    curation["scopeNote"] = (
        "VERIFIED_PUBLIC_C2_LOCAL_L0_CONSTRUCTION nur für a4-d8afd8733f/E067B2A3Radial.a4 als noncomputable def. "
        "Öffentliche Seite byte-identisch, Post/Repeat 323/323, Shell 41/41, Bibliothek 45 Datensätze/41 Seiten mit 6.909/6.909 Zeilen und Atlas 10/10. "
        "Keine Theorem-Herleitung, Ableitung, Clock-Auswahl, RH/M1/T09/SSZ-Aussage, Nanoda, externe Drittprüfung oder andere Kopien-ID-Vollständigkeit."
    )
    curation["finalization"]["status"] = "VERIFIED_PUBLIC_C2_LOCAL_L0_CONSTRUCTION"
    curation["finalization"]["publicVerifiedAt"] = now
    curation["finalization"]["note"] = (
        "C1-Registration plus öffentliche C2-Post/Repeat/Shell/Bibliotheks-/Atlas-Evidenz. Mathematische Konstruktion bleibt LOCAL_L0; "
        "öffentliche Coordinator-Prüfung ist keine externe Drittprüfung. Kein Nanoda, kein RH/M1/T09/SSZ-Abschluss und keine Vollabdeckung der 6.909 Deklarationen."
    )
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = {"schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "public-c2-finalization",
              "finalizedAt": now, "curation": artifact(CURATION_REL), "publicEvidence": public,
              "post": artifact(POST_REL), "repeat": artifact(REPEAT_REL), "shell": artifact(SHELL_REL),
              "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL),
              "scope": "Actual public C2 evidence only; LOCAL_L0 mathematical review, no Nanoda/external review/RH/M1/T09/SSZ closure or other copy-ID completion."}
    out = ROOT / "data/proof-atlas/qa/e067b2a3radial-a4-public-finalization.json"
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("RADIAL_A4_PUBLIC_FINALIZATION_OK", UNIT)
    print("CURATION_SHA256", sha(curation_path))
    print("REPORT_SHA256", sha(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
