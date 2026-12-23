#!/usr/bin/env python3
"""Fail-closed C2 public finalization for a_derivative-6a41c19cdd.

Requires C1 registration, actual canonical public post/repeat 72-check reports,
public shell/library/atlas evidence and a complete 14/14 ingest. Mathematical
review remains LOCAL_L0; no Nanoda/external review/RH/M1/T09/SSZ closure.
"""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a_derivative-6a41c19cdd"
PAGE_REL = "proofs/xi-phase-a-derivative.html"
PAGE_SHA = "258dd0d04ec489ff6f0cd921582391440f12c3aa7e238f0d120eca6c30976c3d"
PUBLIC_BASE = "https://error-wtf.github.io/ssz-research-portal"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
PRE_REL = "data/proof-atlas/qa/xi-phase-a-derivative-public-c1-pre/report.json"
REG_REL = "data/proof-atlas/qa/xi-phase-a-derivative-public-c1-pre/registration.json"
POST_REL = "data/proof-atlas/qa/xi-phase-a-derivative-public-c2-post/report.json"
REPEAT_REL = "data/proof-atlas/qa/xi-phase-a-derivative-public-c2-repeat/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-public-a-derivative/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-public-a-derivative/report.json"
ATLAS_REL = "data/proof-atlas/qa/xi-phase-a-derivative-public-atlas/report.json"
THEME_PRE_REL = "data/proof-atlas/qa/theme-portal-public-c1-pre/report.json"
THEME_REG_REL = "data/proof-atlas/qa/theme-portal-public-c1-pre/theme-registration.json"
THEME_POST_REL = "data/proof-atlas/qa/theme-portal-public-c2-post/report.json"
THEME_REPEAT_REL = "data/proof-atlas/qa/theme-portal-public-c2-repeat/report.json"
THEME_MANIFEST_REL = "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json"
THEME_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-derivative-theme-delta.md"
LEGACY_THEME_IDS = {
    "a4-2fa23dbcce", "a3closed-1122fca9d3", "a4-0d6546b1a1", "a3closed-fada94f6f5",
    "a4-2ec5c2e4eb", "a3closed-48a02cfd15", "endpoint_c_positive-1552b4abf4",
    "weighted_split-59b5a4963b", "gammarec_pos-cfb1586c10", "drec_pos-fca6caf990",
    "one_le_gammarec-b6b8de8aa6", "ratio_eq-a440f61fa6", "a4-d8afd8733f",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def artifact(rel):
    return {"path": rel, "sha256": sha(ROOT / rel)}


def load_report(rel, expected_unit=True):
    report = json.loads((ROOT / rel).read_text(encoding="utf-8"))
    require(report.get("ok") is True, f"report not ok: {rel}")
    require(report.get("base") == PUBLIC_BASE, f"report not canonical public: {rel}")
    if expected_unit:
        require(report.get("unit") == UNIT, f"wrong report unit: {rel}")
    return report


def load_theme_report(rel):
    report = load_report(rel, expected_unit=False)
    require(report.get("pageCount") == 72 and report.get("checkCount") == 970, f"theme report not 72/970: {rel}")
    require(not report.get("failedChecks") and not report.get("failedContrasts") and not report.get("responseErrors"),
            f"theme report failures: {rel}")
    require(not any(row.get("errors") for row in report.get("pages", [])), f"theme row errors: {rel}")
    require(len(report.get("consoleErrors", [])) == 90 and
            all("Content Security Policy" in row.get("text", "") for row in report["consoleErrors"]),
            f"new/changed console diagnostics: {rel}")
    require(len(report.get("pageErrors", [])) == 2 and
            all(row.get("page") == "atlas.html" and "length" in row.get("text", "") for row in report["pageErrors"]),
            f"new/changed page errors: {rel}")
    return report


def main():
    require(sha(ROOT / PAGE_REL) == PAGE_SHA, "local page changed")
    curation_path = ROOT / CURATION_REL
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    public = curation.get("publicEvidence")
    require(isinstance(public, dict), "C1 publicEvidence missing")
    require(public.get("contentSha256") == PAGE_SHA and public.get("httpStatus") == 200, "C1 evidence stale")
    require(public.get("url") == PUBLIC_BASE + "/" + PAGE_REL, "wrong public URL")
    require(public.get("contentVerified") == "public-bytes-byte-identical-to-local", "C1 byte identity missing")
    pre = load_report(PRE_REL)
    post = load_report(POST_REL)
    repeat = load_report(REPEAT_REL)
    for label, report in (("pre", pre), ("post", post), ("repeat", repeat)):
        require(report.get("passed") == report.get("total") == 72, f"{label} not 72/72")
        require(report.get("pageSha256") == report.get("servedPageSha256") == PAGE_SHA, f"{label} page hash stale")
        require(not report.get("consoleErrors") and not report.get("pageErrors") and not report.get("responseErrors"), f"{label} browser errors")
    require((ROOT / PRE_REL).read_bytes() == (ROOT / POST_REL).read_bytes() == (ROOT / REPEAT_REL).read_bytes(),
            "public pre/post/repeat reports are not byte-identical")
    registration = json.loads((ROOT / REG_REL).read_text(encoding="utf-8"))
    require(registration.get("ok") and registration.get("unit") == UNIT, "C1 registration invalid")
    require(registration.get("portalCommit") == public.get("portalCommit"), "registration/content commit mismatch")
    require(registration.get("pageSha256") == PAGE_SHA and registration.get("browserCheckCount") == 72, "registration page/QA mismatch")

    theme_pre = load_theme_report(THEME_PRE_REL)
    theme_post = load_theme_report(THEME_POST_REL)
    theme_repeat = load_theme_report(THEME_REPEAT_REL)
    theme_registration = json.loads((ROOT / THEME_REG_REL).read_text(encoding="utf-8"))
    require(theme_registration.get("ok") and theme_registration.get("portalCommit") == public.get("portalCommit"),
            "theme C1 registration/commit mismatch")
    require(theme_registration.get("browserReport") == THEME_PRE_REL and
            theme_registration.get("browserReportSha256") == sha(ROOT / THEME_PRE_REL), "theme pre registration mismatch")
    require(set(theme_registration.get("curationIds", [])) == LEGACY_THEME_IDS and
            len(theme_registration.get("pages", [])) == 11, "theme registration coverage mismatch")
    theme_manifest = json.loads((ROOT / THEME_MANIFEST_REL).read_text(encoding="utf-8"))
    require(theme_manifest.get("revision") == 3 and len(theme_manifest.get("pages", {})) == 11, "theme manifest invalid")
    require(theme_registration.get("manifest", {}).get("sha256") == sha(ROOT / THEME_MANIFEST_REL), "theme manifest registration stale")
    require("Verdict: VALID" in (ROOT / THEME_REVIEW_REL).read_text(encoding="utf-8"), "theme VALID review missing")
    for page in theme_registration["pages"]:
        rel = page["path"]
        require(rel in theme_manifest["pages"] and page.get("publicSha256") == theme_manifest["pages"][rel]["afterSha256"] == sha(ROOT / rel),
                f"theme public/local hash mismatch: {rel}")
        require(page.get("previousSha256") == theme_manifest["pages"][rel]["beforeSha256"], f"theme before hash mismatch: {rel}")

    shell = load_report(SHELL_REL, expected_unit=False)
    require(shell.get("pageCount") == shell.get("passedPageCount") == 42 and not shell.get("failedLinks"), "public shell not 42/42")
    library = load_report(LIBRARY_REL, expected_unit=False)
    summary = library["summary"]
    require(len(library["checks"]) == 210 and all(x["ok"] for x in library["checks"]), "public library not 210/210")
    require(summary.get("curationRecords") == 46 and summary.get("curatedHtmlPages") == 42 and summary.get("declarations") == 6909, "public library counts")
    pagination = summary["pagination"]
    require(pagination.get("rowsCollected") == 6909 and pagination.get("pagesVisited") == 70
            and pagination.get("missing") == pagination.get("extra") == 0, "public pagination incomplete")
    require(len(library.get("samplePageErrors", [])) == 8, "known public sample-error baseline changed; metric title fix must be documented")
    for rel, expected in library.get("testedInputs", {}).items():
        require(sha(ROOT / rel) == expected, f"public library testedInput stale: {rel}")
    atlas = load_report(ATLAS_REL)
    require(atlas.get("passed") == atlas.get("total") == 10, "public atlas not 10/10")
    work = json.loads((ROOT / "data/proof-atlas/work-queue.json").read_text(encoding="utf-8"))
    require(work["curationRecords"] == 46 and work["fullyComplete14of14"] == 46 and work["staleCount"] == 0, "public ingest not 46 complete")
    require(work["fieldTotals"]["publicly_reachable"] == 46 and work["fieldTotals"]["derivation_verified"] == 46, "public field counts")
    queue = json.loads((ROOT / "data/proof-atlas/queue-items.json").read_text(encoding="utf-8"))
    item = next(row for row in queue["items"] if row["id"] == UNIT)
    require(item["complete"] and item["nextActions"] == [] and all(item["fields"].values()), "unit not complete 14/14")

    now = datetime.now(timezone.utc).isoformat()
    curation["publicQaEvidence"].update({
        "post": {"mode": "public-c2-post", "path": POST_REL, "sha256": sha(ROOT / POST_REL), "passed": 72, "total": 72, "pageSha256": PAGE_SHA},
        "repeat": {"mode": "public-c2-repeat-byte-identical-to-pre-post", "path": REPEAT_REL, "sha256": sha(ROOT / REPEAT_REL), "passed": 72, "total": 72, "pageSha256": PAGE_SHA},
        "publicShell": {"mode": "public-c2-shell", "path": SHELL_REL, "sha256": sha(ROOT / SHELL_REL), "pages": 42,
                        "checks": shell["checkCount"], "links": shell["uniqueLocalLinksChecked"], "failedLinks": 0},
        "publicLibrary": {"mode": "public-c2-library", "path": LIBRARY_REL, "sha256": sha(ROOT / LIBRARY_REL), "checks": 210,
                          "curationRecords": 46, "curatedHtmlPages": 42, "rowsCollected": 6909, "pagesVisited": 70,
                          "knownSampleErrorsCount": 8, "knownSampleErrorsScope": "nur Bestands-CSP-Befunde; der frühere metric.html-Title-Fehler ist nachweisbar behoben; keine neue A_derivative-Regression"},
        "atlasDeepLink": {"mode": "public-c2-atlas", "path": ATLAS_REL, "sha256": sha(ROOT / ATLAS_REL), "passed": 10, "total": 10},
        "themePre": {**artifact(THEME_PRE_REL), "pages": 72, "checks": 970},
        "themePost": {**artifact(THEME_POST_REL), "pages": 72, "checks": 970},
        "themeRepeat": {**artifact(THEME_REPEAT_REL), "pages": 72, "checks": 970},
        "themeRegistration": artifact(THEME_REG_REL),
        "themeManifest": artifact(THEME_MANIFEST_REL),
        "themeReview": artifact(THEME_REVIEW_REL),
        "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
    })
    updates = {
        "publicly_reachable": ("PASS_PUBLIC_C1_BYTE_IDENTICAL", "Canonical public URL, C1 deployment metadata and byte identity", REG_REL),
        "public_content_verified": ("PASS_PUBLIC_C2", "Public pre/post/repeat Chromium interactions, byte-identical reports", POST_REL),
        "public_library_verified": ("PASS_PUBLIC_C2", "Public pagination, all 6.909 rows, 46 records/42 pages", LIBRARY_REL),
        "atlas_deep_link_verified": ("PASS_PUBLIC_C2", "Public Proofs → Atlas → individual page and interaction", ATLAS_REL),
        "portal_shell_verified": ("PASS_PUBLIC_C2", f"Public native shell 42/42, {shell['checkCount']} checks, {shell['uniqueLocalLinksChecked']} links", SHELL_REL),
        "navigation_verified": ("PASS_PUBLIC_C2", "Public navigation/breadcrumbs/theme/mobile", SHELL_REL),
        "theme_portal_verified": ("PASS_PUBLIC_C2", "Public 72/72 pages and 970/970 light/dark/mobile theme checks, pre/post/repeat", THEME_REPEAT_REL),
    }
    for key, (result, procedure, path) in updates.items():
        curation["qualityEvidence"][key] = {"checkedAt": now, "checker": "Coordinator public fetch + Chromium QA",
                                            "contentSha256": sha(ROOT / path), "error": None, "evidencePath": path,
                                            "procedure": procedure, "result": result, "sourceRevision": curation["sourceCommit"]}
    curation["publicVerificationScope"] = (
        "PUBLIC_COORDINATOR_C2: tatsächliche öffentliche Bytes und Chromium-Interaktionen; C1 publicEvidence bindet die geprüfte Content-Revision. "
        "Pre/Post/Repeat 72/72 byte-identisch, Shell 42/42, Bibliothek 210/210, Atlas 10/10 und Theme 72/72 Seiten mit 970/970 Checks in Pre/Post/Repeat. "
        "Initial INVALID und Delta-VALID bleiben LOCAL_L0; Nanoda, Gesamt-Repository-Build und externe Drittprüfung bleiben NOT_RUN. "
        "Acht Bestands-CSP-samplePageErrors sowie 90 CSP-/zwei Atlas-Diagnosen bleiben separat ausgewiesen; der metric.html-Title-Fehler ist behoben.")
    curation["scopeNote"] = (
        "VERIFIED_PUBLIC_C2_LOCAL_L0 nur für a_derivative-6a41c19cdd/RHPhaseParity.A_derivative. "
        "Öffentliche Seite byte-identisch, Pre/Post/Repeat 72/72, Shell 42/42, Bibliothek 46 Datensätze/42 Seiten mit 6.909/6.909 Zeilen, Atlas 10/10 "
        "und öffentliche Theme-Prüfung 72/72 Seiten mit 970/970 Checks in Pre/Post/Repeat. 13 Legacy-Datensätze sind erst nach tatsächlicher öffentlicher "
        "Theme-Nachbindung wieder vollständig. Initial INVALID und Delta-VALID versioniert. Kein neuer Nanoda-Replay, keine externe Drittprüfung, "
        "kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss und keine Vollabdeckung.")
    curation["finalization"]["status"] = "VERIFIED_PUBLIC_C2_LOCAL_L0"
    curation["finalization"]["publicVerifiedAt"] = now
    curation["finalization"]["note"] = (
        "C1-Registrierung plus öffentliche C2-Pre/Post/Repeat/Shell/Bibliotheks-/Atlas-Evidenz. Initial INVALID und Delta-VALID bleiben LOCAL_L0; "
        "öffentliche Coordinator-Prüfung ist keine externe Drittprüfung. Kein Nanoda und kein RH/M1/T09/SSZ-Abschluss.")
    legacy_curations = {}
    theme_post_rows = {row["path"]: row for row in theme_post["pages"]}
    theme_repeat_rows = {row["path"]: row for row in theme_repeat["pages"]}
    for path in sorted((ROOT / "data/proof-atlas/curation").glob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        if record.get("id") not in LEGACY_THEME_IDS:
            continue
        rel = record["detailPage"]["path"]
        entry = theme_manifest["pages"][rel]
        evidence = record.get("publicEvidence", {})
        require(evidence.get("contentSha256") == entry["afterSha256"] and
                evidence.get("portalCommit") == public.get("portalCommit"), f"legacy theme C1 evidence stale: {record['id']}")
        require(record.get("finalization", {}).get("status") == "PUBLIC_THEME_DELTA_REGISTERED_POST_QA_PENDING",
                f"legacy theme C1 status missing: {record['id']}")
        post_row = theme_post_rows[rel]
        repeat_row = theme_repeat_rows[rel]
        post_passed = sum(1 for check in post_row["checks"] if check["ok"])
        repeat_passed = sum(1 for check in repeat_row["checks"] if check["ok"])
        require(post_passed == len(post_row["checks"]) and repeat_passed == len(repeat_row["checks"]),
                f"legacy public theme post/repeat not green: {rel}")
        record.setdefault("publicQaEvidence", {}).update({
            "themeC2Post": {"mode": "public-theme-c2-post", "path": THEME_POST_REL, "sha256": sha(ROOT / THEME_POST_REL),
                            "passed": post_passed, "total": len(post_row["checks"]), "pageSha256": entry["afterSha256"]},
            "themeC2Repeat": {"mode": "public-theme-c2-repeat", "path": THEME_REPEAT_REL, "sha256": sha(ROOT / THEME_REPEAT_REL),
                              "passed": repeat_passed, "total": len(repeat_row["checks"]), "pageSha256": entry["afterSha256"]},
        })
        record["qualityEvidence"]["public_content_verified"] = {
            "procedure": "Actual public C1 bytes plus public C2 post/repeat light/dark/mobile theme interactions",
            "checker": "Coordinator public fetch + Chromium QA", "checkedAt": now,
            "sourceRevision": record["sourceCommit"], "contentSha256": entry["afterSha256"],
            "result": "PASS_PUBLIC_C2_THEME_DELTA", "evidencePath": THEME_REPEAT_REL, "error": None,
        }
        finalization = record["finalization"]
        finalization["status"] = finalization.get("previousStatus") or "VERIFIED_PUBLIC_C2_LOCAL_L0"
        finalization["themeDelta"] = {
            "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "verifiedAt": now,
            "previousContentSha256": entry["beforeSha256"], "contentSha256": entry["afterSha256"],
            "pre": THEME_PRE_REL, "post": THEME_POST_REL, "repeat": THEME_REPEAT_REL,
        }
        record["themeDeltaScopeNote"] = (
            "VERIFIED_PUBLIC_C2_THEME_DELTA_LOCAL_L0: tatsächliche öffentliche C1-Bytes sowie grüne öffentliche "
            "C2-Post-/Repeat-Theme-, Shell-, Bibliotheks- und Atlas-Nachweise. Vorherige Public Evidence bleibt in "
            "publicEvidenceHistory. Reine Präsentationsänderung; keine neue mathematische Verifikation und kein "
            "RH-/M1/T09-/SSZ-Abschluss."
        )
        path.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        legacy_curations[record["id"]] = artifact(path.relative_to(ROOT).as_posix())
    require(set(legacy_curations) == LEGACY_THEME_IDS, "not all legacy theme records finalized")

    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = {"schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "public-c2-finalization", "finalizedAt": now,
              "curation": artifact(CURATION_REL), "publicEvidence": public, "pre": artifact(PRE_REL),
              "post": artifact(POST_REL), "repeat": artifact(REPEAT_REL), "shell": artifact(SHELL_REL),
              "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL),
              "themePre": artifact(THEME_PRE_REL), "themePost": artifact(THEME_POST_REL),
              "themeRepeat": artifact(THEME_REPEAT_REL), "themeRegistration": artifact(THEME_REG_REL),
              "themeManifest": artifact(THEME_MANIFEST_REL), "themeReview": artifact(THEME_REVIEW_REL),
              "legacyThemeCurations": legacy_curations,
              "scope": "Actual public C2 evidence only, including 13 legacy theme records; initial INVALID and delta VALID remain LOCAL_L0; no Nanoda/external review/RH/M1/T09/SSZ closure."}
    out = ROOT / "data/proof-atlas/qa/xi-phase-a-derivative-public-finalization.json"
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_A_DERIVATIVE_PUBLIC_FINALIZATION_OK", UNIT)
    print("CURATION_SHA256", sha(curation_path))
    print("REPORT_SHA256", sha(out))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"PUBLIC_FINALIZATION_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
