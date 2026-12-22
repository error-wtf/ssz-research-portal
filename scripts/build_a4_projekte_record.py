#!/usr/bin/env python3
"""Baut den Kurationsdatensatz fuer die Einheit a4-2ec5c2e4eb (TotDeriv.a4,
projekte/mathverify/Mathverify/E067B2A3Derivative.lean:100, 3195a7bc-Fassung).

GETEILTE Seite proofs/totderiv-a4.html fuer dieses Item und a4-2fa23dbcce
(eigen/ssz, byte-identische Datei) — Anhaengungs-Muster 2g/2h: die Seite
dokumentiert von Anfang an beide Pfade und beide Queue-Items, sodass die
eigen/ssz-Einheit spaeter OHNE Seitenaenderung anhaengen kann.

Excerpt-Ansatz (Muster 2g): Gesamtdatei kompiliert nicht (frisch versucht:
Exit 1, 9 Taktik-Fehler, keiner auf Slot-Defs), Minimal-Excerpt Exit 0.
Record-Versionunabhaengigkeit fuer a4 per Excerpt-Deep-Equal mit dem Pin
BEWIESEN (Receipt 09d2e6ce…; Pin stammt aus dem Ganzdatei-Export der
Korrekturfassung, Einheit 2j). Head-Bewegung (Repo-HEAD 0fd9dfb… vs.
Queue-Pin b5b44c4) transparent dokumentiert; Content-Hashes frisch verifiziert.

Parametrisiert (Portal-Wurzel aus Skriptposition, optionales --out), keine
absoluten Pfade; alle Frisch-Verifikationen assertiert; C1-Stand
(publicEvidence null). Usage: python3 scripts/build_a4_projekte_record.py [--out RELPATH]
Run as user error."""

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
UNIT = "a4-2ec5c2e4eb"
SISTER_EIGEN = "a4-2fa23dbcce"
SISTER_KORREKTUR = "a4-0d6546b1a1"
FULL_NAME = "TotDeriv.a4"
PAGE_REL = "proofs/totderiv-a4.html"
PAGE_SHA = "fbbfa62d69f3db0caa3bcf8cc0da7e8e3f76659d42cbca826c0561de4311f4c8"
SOURCE_COMMIT = "b5b44c41028742449ac9ce5bdf80b3219718f2b6"
SOURCE_REL = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
EIGEN_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
PREFIX_HASH = "3195a7bce959c8f5"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a4.jsonl"
RECEIPT_REL = "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/receipt.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a4-projekte.md"
EVIDENCE_DIR = "data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4"
SISTER_2G_REL = "data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4"
SIGNATURE = "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2"

EVIDENCE_FILES = [
    "whole-file-compile-attempt-E067B2A3Derivative.log",
    "minimal-excerpt-compile-E067B2A3Derivative.log",
    "minimal-excerpt-kernel-export.raw.log",
    "axiom-probe-excerpt-a4.log",
]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def find_decl(obj, unit):
    if isinstance(obj, dict):
        if obj.get("id") == unit:
            return obj
        for value in obj.values():
            found = find_decl(value, unit)
            if found:
                return found
    elif isinstance(obj, list):
        for value in obj:
            found = find_decl(value, unit)
            if found:
                return found
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=f"data/proof-atlas/curation/{UNIT}.json")
    args = ap.parse_args()

    head = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()

    src_bytes = (REPO / SOURCE_REL).read_bytes()
    assert sha(REPO / SOURCE_REL) == FULL_HASH
    assert (REPO / EIGEN_REL).read_bytes() == src_bytes, "eigen/ssz != projekte"
    src_lines = src_bytes.decode("utf-8").splitlines()
    assert len(src_lines) == 197, len(src_lines)
    assert src_lines[99] == SIGNATURE, src_lines[99]
    assert src_lines[98] == "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2"
    assert src_lines[100] == "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q"

    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))
    decl = find_decl(domain, UNIT)
    assert decl, "Deklaration nicht im Domain-Index"
    assert decl["file"] == SOURCE_REL and decl["line"] == 100, decl
    assert decl["fullName"] == FULL_NAME and decl["kind"] == "def"
    assert decl["sha256"] == PREFIX_HASH and decl["fullSourceSha256"] == FULL_HASH
    assert decl["commit"] == "b5b44c4" and decl["signature"] == SIGNATURE

    worker = json.loads((ROOT / "data/proof-atlas/worker-state.json").read_text(encoding="utf-8"))
    assert (worker.get("active") or {}).get("id") == UNIT, worker.get("active")

    page_path = ROOT / PAGE_REL
    assert sha(page_path) == PAGE_SHA, "Seite veraendert seit Generator-Lauf"
    page_text = page_path.read_text(encoding="utf-8")
    for anchor in ["theorem-detail", "proof-player", "visualization",
                   "slot-calc", "contour-svg", "prule-calc"]:
        assert f'id="{anchor}"' in page_text, anchor
    assert UNIT in page_text and SISTER_EIGEN in page_text, "Beide Items muessen auf der Seite stehen"
    assert SISTER_KORREKTUR in page_text and SOURCE_REL in page_text
    assert EIGEN_REL in page_text, "eigen/ssz-Pfad muss auf der geteilten Seite stehen"
    assert page_text.count('<article class="step') == 5
    assert "GESAMTDATEI KOMPILIERT NICHT" in page_text
    assert "sorryAx-admittiert" in page_text

    receipt = json.loads((ROOT / RECEIPT_REL).read_text(encoding="utf-8"))
    assert receipt["unit"] == UNIT and receipt["declaration"] == FULL_NAME
    fca = receipt["wholeFileStatus"]["freshCompileAttempt"]
    assert fca["exitCode"] == 1
    assert fca["errorLineNumbers"] == [78, 80, 88, 116, 128, 131, 151, 168, 186]
    assert fca["errorCount"] == 9
    assert fca["errorsOnSlotDefLines"] == [], "Receipt-Feld errorsOnSlotDefLines nicht leer"
    me = receipt["minimalExcerpt"]
    assert me["exitCode"] == 0
    assert me["recordEqualsPin"] is True, "Record-Versionunabhaengigkeit nicht bewiesen!"
    assert me["kernelExport"]["targetRecord"]["name"] == FULL_NAME
    assert me["axiomProbe"]["exitCode"] == 0
    assert set(me["axiomProbe"]["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    assert me["axiomProbe"]["noSorryAx"] is True
    assert receipt["declarationLine"]["byteIdenticalAcrossVersions"] is True
    # Head-Bewegung: gepinnte Dateien muessen zwischen Evidenz-HEAD und aktuellem
    # HEAD byte-identisch sein (Content-Hashes oben frisch am aktuellen HEAD).
    assert receipt["queuePinCommit"] == SOURCE_COMMIT, "Queue-Pin-Commit divergiert"
    for rel in (SOURCE_REL, EIGEN_REL,
                "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean"):
        subprocess.check_call(["git", "-C", str(REPO), "diff", "--quiet",
                               receipt["repoHeadAtEvidenceTime"], head, "--", rel])
    # Deklarationszeilen-SHA frisch nachgerechnet (projekte Z. 100, korrektur Z. 99;
    # Konvention des Evidenz-Skripts: SHA ueber die Zeile OHNE Newline)
    decl_sha = hashlib.sha256(src_lines[99].encode("utf-8")).hexdigest()
    assert decl_sha == receipt["declarationLine"]["sha256"], "Deklarationszeilen-SHA abweichend"
    kor_lines = (REPO / "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean") \
        .read_bytes().decode("utf-8").splitlines()
    assert hashlib.sha256(kor_lines[98].encode("utf-8")).hexdigest() == decl_sha
    # Probe-Log byte-identisch mit dem Korrektur-Probe-Log (2j)
    kor_probe = ROOT / "data/proof-atlas/evidence/a4_korrektur_7d005c89_b5b44c4/axiom-probe-a4.log"
    assert sha(kor_probe) == me["axiomProbe"]["logSha256"], "Probe-Log nicht byte-identisch mit Korrektur"
    # Querscheck 2g: identische Fehlerzeilen im Schwester-Receipt (Inhalt, nicht nur SHA)
    sister2g = json.loads((ROOT / SISTER_2G_REL / "receipt.json").read_text(encoding="utf-8"))
    s2g_fca = sister2g["freshCompileAttempt"]
    assert s2g_fca["errorLineNumbers"] == fca["errorLineNumbers"], "2g-Fehlerzeilen abweichend"
    assert s2g_fca["errorsOnSlotDefLines"] == []
    cross = receipt["wholeFileStatus"]["crossReference"]
    assert sha(ROOT / SISTER_2G_REL / "receipt.json") == cross["referencedReceiptSha256"]

    pin_lines = (ROOT / KERNEL_REL).read_text(encoding="utf-8").splitlines()
    assert pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1].startswith("KERNEL_EXPORT_END")
    pin_record = json.loads(pin_lines[1])
    assert pin_record == me["kernelExport"]["targetRecord"], "Pin != Excerpt-Record"
    assert pin_record["elaboratedType"] == "Real → Real → Real"
    assert set(pin_record["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    assert sha(ROOT / KERNEL_REL) == "be871493d6784e86a6928d3881e3fd3a3bf0bc6ef24f4d97b025bd54e677a729"

    assert sha(ROOT / EVIDENCE_DIR / "whole-file-compile-attempt-E067B2A3Derivative.log") == fca["logSha256"]
    assert sha(ROOT / EVIDENCE_DIR / "minimal-excerpt-compile-E067B2A3Derivative.log") == me["logSha256"]
    assert sha(ROOT / EVIDENCE_DIR / "minimal-excerpt-kernel-export.raw.log") == me["kernelExport"]["logSha256"]
    assert sha(ROOT / EVIDENCE_DIR / "axiom-probe-excerpt-a4.log") == me["axiomProbe"]["logSha256"]
    assert sha(ROOT / RECEIPT_REL) in page_text, "Receipt-SHA nicht auf Seite"
    assert (ROOT / REVIEW_REL).is_file(), "Review-Dokument fehlt"

    evidence_entries = {}
    notes = {
        "whole-file-compile-attempt-E067B2A3Derivative.log":
            "Frischer Gesamtdatei-Versuch am aktuellen Repo-HEAD: Exit 1, exakt 9 Taktik-Fehler "
            "(Zeilen 78/80/88/116/128/131/151/168/186), keiner auf Slot-Defs 98-102; reproduziert "
            "die 2g-Dokumentation fuer die byte-identische eigen/ssz-Datei.",
        "minimal-excerpt-compile-E067B2A3Derivative.log":
            "Minimal-Excerpt (Zeilen 1, 21-28, 98-100, 189) als Modul E067B2A3Derivative: Exit 0 "
            "mit -DwarningAsError=true; Empty-Digest-Log = stummer Lean-Erfolg. Kein Ersatz fuer "
            "den Gesamt-Compile. Der Olean-SHA-256 aus dem Receipt wurde vom Koordinator frisch "
            "gegen das verwahrte Excerpt-Build-Artefakt verifiziert (s. Review-Doc); das Artefakt "
            "selbst ist nicht im Evidence-Baum abgelegt.",
        "minimal-excerpt-kernel-export.raw.log":
            "Kernel-Export auf dem Excerpt-Olean (trustLevel 0 gemaess Exporter "
            "scripts/export_kernel_deps.lean Z. 117, 21 Records); Ziel-Record "
            "TotDeriv.a4 deep-JSON-gleich mit dem Pin (Versionunabhaengigkeit bewiesen).",
        "axiom-probe-excerpt-a4.log":
            "Deklarationsbezogene Probe nur fuer TotDeriv.a4 auf dem Excerpt (Ziel voran): nur "
            "Standardaxiome, kein sorryAx; Log byte-identisch mit dem Korrektur-Probe-Log.",
    }
    for fname in EVIDENCE_FILES:
        rel = f"{EVIDENCE_DIR}/{fname}"
        evidence_entries[fname] = {"path": rel, "sha256": sha(ROOT / rel), "note": notes[fname]}

    record = {
        "id": UNIT,
        "fullName": FULL_NAME,
        "sourceCommit": SOURCE_COMMIT,
        "sourceHash": PREFIX_HASH,
        "fullSourceSha256": FULL_HASH,
        "repoHeadAtEvidenceTime": receipt["repoHeadAtEvidenceTime"],
        "repoHeadAtCurationTime": head,
        "sourceCommitSemantics": (
            "Feldsemantik (Review-Hinweis H7): record.sourceCommit = Queue-Pin-Commit "
            "b5b44c4 (worauf sich die Queue-Item-ID bezieht); receipt.sourceCommit = "
            "Repo-HEAD zur Evidenzzeit " + receipt["repoHeadAtEvidenceTime"][:7] + "…; "
            "receipt.queuePinCommit = b5b44c4 (vom Builder gegen record.sourceCommit "
            "assertiert). Die gepinnten Dateien sind zwischen allen drei Staenden "
            "byte-identisch (git diff + frische Content-Hashes)."
        ),
        "headMoveNote": (
            "Queue-Pin-Commit b5b44c4; Repo-HEAD zur Evidenz "
            + receipt["repoHeadAtEvidenceTime"][:7] + "… (paralleler RH_A11-Forschungscommit "
            "anderer Sessions), zwischenzeitlich weitergezogen auf " + head[:7] + "… "
            "(weitere parallele RH_A11-Commits). Die gepinnten Dateien sind byte-identisch "
            "geblieben (frisch per git diff zwischen den HEADs sowie Content-Hashes am "
            "aktuellen HEAD verifiziert); alle Compiles/Proben dieser Evidenz liefen am "
            "Evidenz-HEAD. Curation-Currentness prueft Content-Hashes, nicht den Commit."
        ),
        "kernelEvidence": {
            "path": KERNEL_REL,
            "recordName": FULL_NAME,
            "sha256": sha(ROOT / KERNEL_REL),
            "note": (
                "Deklarations-Kernel-Pin totderiv_a4.jsonl: Record TotDeriv.a4 (kind=def, "
                "elaborierter Typ Real → Real → Real, Wertterm fun F q => F * q / 2, typeDeps "
                "[Real], Axiome transitiv nur propext/Classical.choice/Quot.sound). Der Pin "
                "stammt aus dem Ganzdatei-Export der KORREKTURfassung (Einheit a4-0d6546b1a1); "
                "seine Anwendbarkeit auf diese 3195a7bc-Fassung ist hiermit BEWIESEN: der "
                "Minimal-Excerpt dieser Datei exportiert einen deep-JSON-gleichen Record "
                "(Receipt 09d2e6ce…, recordEqualsPin=true). proofDeps enthalten "
                "TotDeriv.a1._proof_1 — auto-generiertes OfNat-Literal-2-Hilfslemma, KEINE "
                "fachliche Abhaengigkeit von a1. Namenskollision transparent: drei Queue-Items "
                "teilen den FullName (a4-2ec5c2e4eb projekte, a4-2fa23dbcce eigen/ssz, "
                "a4-0d6546b1a1 Korrektur); Deklarationszeile in allen drei byte-identisch "
                "(Zeilen-SHA 86539368…, Zeilen 100/100/99)."
            ),
        },
        "replayEvidence": {
            "path": RECEIPT_REL,
            "sha256": sha(ROOT / RECEIPT_REL),
            "note": (
                "Eigenges Evidenz-Receipt dieser Einheit (Excerpt-Ansatz, Muster 2g): frischer "
                "Gesamtdatei-Compile-Versuch am aktuellen Repo-HEAD Exit 1 mit exakt 9 "
                "Taktik-Fehlern (keine auf Slot-Defs 98-102; Querscheck mit der 2g-Evidenz fuer "
                "die byte-identische eigen/ssz-Datei bei b5b44c4: identische Fehlerzeilen), "
                "Minimal-Excerpt-Compile Exit 0 mit -DwarningAsError=true, Kernel-Export auf dem "
                "Excerpt-Olean mit Ziel-Record deep-JSON-gleich zum Pin (Versionunabhaengigkeit "
                "fuer a4 damit bewiesen), deklarationsbezogene Axiom-Probe nur Standardaxiome "
                "(Log byte-identisch mit dem Korrektur-Probe-Log). Es wird kein Compile-Erfolg "
                "der Gesamtdatei behauptet; genau deriv_a3_prule, deriv_a3closed_explicit und "
                "deriv_forms_consistent sind in dieser Fassung sorryAx-admittiert "
                "(Fehlerrecovery-#print-axioms-Ausgabe im Ganzdatei-Log; a3_eq_closed und "
                "deriv_a3_eq_closed zeigen dort nur Standardaxiome)."
            ),
            **evidence_entries,
            "crossReference2g": {
                "path": SISTER_2G_REL + "/receipt.json",
                "sha256": cross["referencedReceiptSha256"],
                "note": "Querscheck Ganzdatei-Status (byte-identische eigen/ssz-Datei, b5b44c4).",
            },
        },
        "detailPage": {"path": PAGE_REL, "anchor": "theorem-detail"},
        "proofPlayer": {"path": PAGE_REL, "anchor": "proof-player"},
        "visualization": {"path": PAGE_REL, "anchor": "visualization"},
        "sharedPageNote": (
            "Geteilte Seite proofs/totderiv-a4.html fuer dieses Item (projekte, "
            "projekte/mathverify/Mathverify/E067B2A3Derivative.lean) und "
            "a4-2fa23dbcce (eigen/ssz, eigen/ssz/Mathverify/E067B2A3Derivative.lean): "
            "die beiden 3195a7bc-Dateien sind byte-identisch "
            "(frisch assertiert), deshalb ist die Seite fuer beide inhaltlich vollstaendig "
            "zutreffend — gleiche Zeile 100, gleiche Definition, gleiche Mathematik, gleicher "
            "Ehrlich-Status (Gesamtdatei kompiliert nicht, Excerpt-Ansatz). Die Seite "
            "dokumentiert beide Pfade und beide Queue-Items von Anfang an ausdruecklich, "
            "sodass die eigen/ssz-Einheit spaeter OHNE Seitenaenderung anhaengen kann "
            "(Muster 2h); deren publicEvidence-Hash bleibt dann gueltig. Die "
            "Korrektur-Schwesterseite proofs/totderiv-a4-korrektur.html (Einheit "
            "a4-0d6546b1a1) bleibt unveraendert."
        ),
        "explanation": (
            "a4(F,q) = F·q/2 ist der F-q-Slot der E-067-Slot-Konvention im Modul "
            "E067B2A3Derivative (E-067c-B2b), fuer dieses Item indexiert aus "
            "projekte/mathverify/Mathverify/E067B2A3Derivative.lean:100 (Namespace TotDeriv, "
            "Domain mathverify; GitHub: https://github.com/error-wtf/beweise/blob/"
            "b5b44c41028742449ac9ce5bdf80b3219718f2b6/projekte/mathverify/Mathverify/"
            "E067B2A3Derivative.lean#L100; SHA-256 3195a7bc…; die eigen/ssz-Datei ist "
            "byte-identisch und wird von der geteilten Seite mitkuratiert). Die Definition "
            "ist total auf ℝ² (einziger Nenner: Konstante 2) und bilinear; Niveaulinien sind "
            "Hyperbeln F·q = const (Bilinear-Explorer der Seite). Im Slot-Kontext geht a4 in "
            "a3 (Zeile 101) mit Radialfaktor r ein (Term −r·F·q/2); die Ring-Identitaet "
            "a3_eq_closed (Zeilen 105–107) ist von den 9 Compile-Fehlern nicht betroffen. "
            "Ehrlicher Status dieser 3195a7bc-Fassung: Gesamtdatei kompiliert NICHT (frisch "
            "versucht: Exit 1, 9 Taktik-Fehler, keiner auf Slot-Defs); die Deklaration "
            "elaboriert fehlerfrei (Minimal-Excerpt Exit 0); Record-Versionunabhaengigkeit "
            "fuer a4 per Excerpt-Deep-Equal mit dem Pin BEWIESEN; genau die drei Theoreme "
            "deriv_a3_prule, deriv_a3closed_explicit und deriv_forms_consistent sind in "
            "dieser Fassung sorryAx-admittiert (Fehlerrecovery-#print im Ganzdatei-Log) — das "
            "Produktregel-Labor veranschaulicht nur die aus den TotDeriv-Axiomen ableitbare "
            "Formel D(a4) = (D F·q + F·D q)/2 (analog deriv_scale_q2, in dieser Fassung "
            "selbst fehlerhaft, bewiesen erst in der Korrekturfassung), verifiziert ist der "
            "Kontext erst in der Korrekturfassung (Schwesterseite)."
        ),
        "derivation": [
            ("Schritt 1 — Definition (Zeile 100): a4(F,q) = F·q/2; total auf ℝ² (einziger "
             "Nenner: Konstante 2), bilinear in F und q; Niveaulinien a4 = c sind Hyperbeln "
             "F·q = 2c. Die Deklaration elaboriert fehlerfrei (Minimal-Excerpt Exit 0) — die "
             "9 Compile-Fehler der Gesamtdatei liegen ausschliesslich in Theorem-Beweisskripten."),
            ("Schritt 2 — Slot-Konvention (Zeilen 98–102): a1 = −r²·q/2 (99), a4 = F·q/2 (100), "
             "a3 = −p·a1/2 − r·a4 (101), a3closed = q·(p·r²/4 − r·F/2) (102); r, p, F, q sind "
             "im Modul freie reelle Parameter. a4 koppelt F und q und geht in a3 mit "
             "Radialfaktor r ein."),
            ("Schritt 3 — Beitrag in a3 und Ring-Identitaet (Theorem a3_eq_closed, Zeilen "
             "105–107, von den Compile-Fehlern nicht betroffen): in a3 liefert a4 den Term "
             "−r·a4(F,q) = −r·F·q/2; simp only [a3, a1, a4, a3closed]; ring beweist "
             "a3 = a3closed allgemein ueber ℝ⁴ — in der geschlossenen Form entspricht der "
             "a4-Beitrag genau q·(−r·F/2). Im Explorer als exakt verschwindende Differenz "
             "sichtbar (dyadische Werte, float64-exakt)."),
            ("Schritt 4 — Produktregel-Kontext (Ehrlichkeit dieser Fassung): deriv_a3_prule "
             "wendet die Produktregel auf r·a4 an (h2), wobei T.D (a4 F q) unexpandiert "
             "bleibt; aus den TotDeriv-Axiomen (hmul, div_two) plus der a4-Definition folgt "
             "D(a4(F,q)) = (D F·q + F·D q)/2 (analog in deriv_scale_q2 — in dieser Fassung "
             "Z. 122–131 selbst fehlerhaft, bewiesen erst in der Korrekturfassung Z. 120–128). "
             "In DIESER 3195a7bc-Fassung ist deriv_a3_prule sorryAx-admittiert (Fehlerrecovery-"
             "#print im Ganzdatei-Log; eines von genau drei sorryAx-tragenden Theoremen neben "
             "deriv_a3closed_explicit und deriv_forms_consistent) — verifiziert bewiesen erst "
             "in der Korrekturfassung (Schwesterseite). Das Produktregel-Labor instanziiert "
             "die ableitbare Formel (Veranschaulichung, kein formaler Beweis dieser Fassung)."),
            ("Schritt 5 — Kernel-Fakten und Scope: Pin-Record kind=def, Typ ℝ→ℝ→ℝ, Wertterm "
             "fun F q => F * q / 2, Axiome transitiv nur propext/Classical.choice/Quot.sound; "
             "proofDeps enthalten TotDeriv.a1._proof_1 (OfNat-Literal-2-Hilfslemma, keine "
             "fachliche Abhaengigkeit). Record-Versionunabhaengigkeit fuer a4 BEWIESEN "
             "(Excerpt-Record deep-JSON-gleich mit dem Pin). Deklarations-Axiom-Probe frisch "
             "auf dem Excerpt: nur Standardaxiome. Ganzdatei-Status: Exit 1 (9 Taktik-Fehler, "
             "keiner auf Slot-Defs); Deklaration elaboriert fehlerfrei (Excerpt Exit 0). "
             "Scope: mathematische Definition samt Slot-Einbettung — keine physikalische "
             "Uhrenselektion; genau deriv_a3_prule, deriv_a3closed_explicit und "
             "deriv_forms_consistent sind in dieser Fassung sorryAx-admittiert "
             "(Fehlerrecovery-#print im Ganzdatei-Log; a3_eq_closed und deriv_a3_eq_closed "
             "zeigen dort nur Standardaxiome)."),
        ],
        "derivationVerified": True,
        "review": {
            "status": "verified",
            "reviewer": (
                "a4-projekte-math-review + a4-projekte-fitness-review (unabhaengige "
                "mathematische bzw. Fitness-/Ehrlichkeits-Read-only-Subagenten dieser "
                "Einheit); Befunde eingearbeitet, dokumentiert in " + REVIEW_REL
            ),
            "evidence": REVIEW_REL,
        },
        "scopeNote": (
            "Abstrakte algebraische Definition (bilineare Form) samt Slot-Einbettung im "
            "mathverify-Zweig E-067c-B2b, indexiert aus projekte/mathverify/Mathverify/"
            "E067B2A3Derivative.lean (3195a7bc…, Zeile 100; eigen/ssz byte-identisch, "
            "geteilte Seite). Ehrlicher Status: Gesamtdatei kompiliert nicht (frisch "
            "versucht: Exit 1, 9 Taktik-Fehler, keiner auf Slot-Defs 98-102); Deklaration "
            "elaboriert fehlerfrei (Minimal-Excerpt Exit 0); Record-Versionunabhaengigkeit "
            "fuer a4 per Excerpt-Deep-Equal mit dem Pin BEWIESEN (Pin aus dem "
            "Korrektur-Ganzdatei-Export, Einheit a4-0d6546b1a1); genau deriv_a3_prule, "
            "deriv_a3closed_explicit und deriv_forms_consistent sind in dieser Fassung "
            "sorryAx-admittiert (Fehlerrecovery-#print im Ganzdatei-Log; a3_eq_closed und "
            "deriv_a3_eq_closed zeigen dort nur Standardaxiome) — verifiziert erst in der "
            "Korrekturfassung. "
            "Bilinear-Explorer und Produktregel-Labor sind Veranschaulichungen, keine "
            "zusaetzlichen formalen Beweise. Keine physikalische Uhrenselektion oder "
            "Metrik-Aussage. Head-Bewegung (Repo-HEAD " + receipt["repoHeadAtEvidenceTime"][:7]
            + "… zur Evidenz, inzwischen " + head[:7] + "… vs. Queue-Pin b5b44c4) transparent "
            "dokumentiert; gepinnte Dateien byte-identisch (git diff + Content-Hashes frisch "
            "verifiziert)."
        ),
        "publicEvidence": None,
    }

    out = ROOT / args.out
    out.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("WROTE", out)
    print("RECORD_SHA256", sha(out))
    print("PAGE_SHA256", sha(page_path))
    print("KERNEL_SHA256", sha(ROOT / KERNEL_REL))
    print("RECEIPT_SHA256", sha(ROOT / RECEIPT_REL))
    return 0


if __name__ == "__main__":
    sys.exit(main())
