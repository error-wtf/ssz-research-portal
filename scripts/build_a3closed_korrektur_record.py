#!/usr/bin/env python3
"""Baut den Kurationsdatensatz fuer die Korrekturfassungs-Einheit
a3closed-fada94f6f5 (TotDeriv.a3closed, forschung/mathverify-korrektur/
Mathverify/E067B2A3Derivative.lean, Fassung 7d005c89…).

Entscheidung eigene Seite (Handover Abschnitt 6): die Korrekturdatei kompiliert
als Ganzes (frisch Exit 0 mit -DwarningAsError=true; im hash-gepinnten
Volld-Replay STRENG_NANODA) und ist nicht byte-identisch mit den
3195a7bc-Originalvorlagen, deren geteilte Seite proofs/totderiv-a3closed.html
"Gesamtdatei kompiliert nicht" dokumentiert. Diese Einheit erhaelt deshalb die
eigene Seite proofs/totderiv-a3closed-korrektur.html; die Schwesterseite und
deren publicEvidence bleiben unveraendert gueltig.

Der Builder ist parametrisiert (Portal-Wurzel aus der Skriptposition, optionales
--out) und enthaelt keine absoluten Pfade; er fuehrt alle Frisch-Verifikationen
aus (git-HEAD, Quell-Pins, Domain-Deklaration, Claim, Seiten-Anker und -SHA,
Receipt-Fakten, gepinnter Kernel-Record, Schwester-Datensaetze) und schreibt den
Datensatz im C1-Stand (publicEvidence null; die Registration erfolgt in C2).

Usage: python3 scripts/build_a3closed_korrektur_record.py [--out RELPATH]
Run as user error."""

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
UNIT = "a3closed-fada94f6f5"
SISTER_EIGEN = "a3closed-1122fca9d3"
SISTER_PROJEKTE = "a3closed-48a02cfd15"
FULL_NAME = "TotDeriv.a3closed"
PAGE_REL = "proofs/totderiv-a3closed-korrektur.html"
PAGE_SHA = "304df33cb5b89fb8fda491e98e6b3d4a527d3af43f88d41b1ecf7818df71859b"
SISTER_PAGE_REL = "proofs/totderiv-a3closed.html"
SOURCE_COMMIT = "b5b44c41028742449ac9ce5bdf80b3219718f2b6"
KORREKTUR_REL = "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "7d005c8948c1d7ace968862b60d2a80481004121db257f4c82dfaacb8a1771ca"
PREFIX_HASH = "7d005c8948c1d7ac"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl"
RECEIPT_REL = "data/proof-atlas/evidence/a3closed_korrektur_7d005c89_b5b44c4/receipt.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a3closed-korrektur.md"
EVIDENCE_DIR = "data/proof-atlas/evidence/a3closed_korrektur_7d005c89_b5b44c4"
SIGNATURE = "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)"

EVIDENCE_FILES = [
    "wholeFileCompileLog", "axiomProbeModuleWideLog", "kernelExportLog",
    "statementComparisonEntry", "statementComparisonCheckLog", "strictReplayExcerpt",
]
EVIDENCE_FILE_NAMES = {
    "wholeFileCompileLog": "whole-file-compile-E067B2A3Derivative.log",
    "axiomProbeModuleWideLog": "axiom-probe-module-wide.log",
    "kernelExportLog": "whole-file-kernel-export.raw.log",
    "statementComparisonEntry": "statement-comparison-entry.json",
    "statementComparisonCheckLog": "compare-statements-check.log",
    "strictReplayExcerpt": "strict-replay-quittung-excerpt.json",
}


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
    assert head == SOURCE_COMMIT, head

    src_bytes = (REPO / KORREKTUR_REL).read_bytes()
    assert sha(REPO / KORREKTUR_REL) == FULL_HASH
    src_lines = src_bytes.decode("utf-8").splitlines()
    assert len(src_lines) == 203, len(src_lines)
    assert src_lines[100] == SIGNATURE, src_lines[100]
    assert src_lines[97] == "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2"
    assert src_lines[98] == "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2"
    assert src_lines[99] == "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q"
    assert src_lines[103] == "theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by"

    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))
    decl = find_decl(domain, UNIT)
    assert decl, "Deklaration nicht im Domain-Index"
    assert decl["file"] == KORREKTUR_REL and decl["line"] == 101, decl
    assert decl["fullName"] == FULL_NAME and decl["kind"] == "def"
    assert decl["sha256"] == PREFIX_HASH and decl["fullSourceSha256"] == FULL_HASH
    assert decl["commit"] == "b5b44c4"

    worker = json.loads((ROOT / "data/proof-atlas/worker-state.json").read_text(encoding="utf-8"))
    assert (worker.get("active") or {}).get("id") == UNIT, worker.get("active")

    page_path = ROOT / PAGE_REL
    assert sha(page_path) == PAGE_SHA, "Seite veraendert seit Generator-Lauf"
    page_text = page_path.read_text(encoding="utf-8")
    for anchor in ["theorem-detail", "proof-player", "visualization",
                   "deriv-panel", "deriv-calc"]:
        assert f'id="{anchor}"' in page_text, anchor
    assert UNIT in page_text, "Seite dokumentiert dieses Queue-Item nicht"
    assert KORREKTUR_REL in page_text, "Seite dokumentiert den Korrektur-Pfad nicht"
    assert SISTER_EIGEN in page_text and SISTER_PROJEKTE in page_text, \
        "Seite dokumentiert die Namenskollision nicht"
    assert page_text.count('<article class="step') == 7

    # Schwestern unveraendert (eigene Seite -> deren publicEvidence bleibt gueltig)
    for sister, spage in [(SISTER_EIGEN, SISTER_PAGE_REL), (SISTER_PROJEKTE, SISTER_PAGE_REL)]:
        srec = json.loads((ROOT / f"data/proof-atlas/curation/{sister}.json").read_text(encoding="utf-8"))
        assert srec["publicEvidence"]["contentSha256"] == sha(ROOT / spage), \
            f"Schwester-publicEvidence veraltet: {sister}"

    receipt = json.loads((ROOT / RECEIPT_REL).read_text(encoding="utf-8"))
    assert receipt["unit"] == UNIT and receipt["declaration"] == FULL_NAME
    assert receipt["freshWholeFileCompile"]["exitCode"] == 0
    assert receipt["kernelExport"]["targetRecordEqualsPinnedExport"] is True
    assert len(receipt["moduleWideAxiomProbe"]["declarations"]) == 20
    assert len(receipt["freshWholeFileCompile"]["ownPrintAxiomsOutputs"]) == 7
    assert all(set(o["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
               for o in receipt["freshWholeFileCompile"]["ownPrintAxiomsOutputs"])
    assert receipt["moduleWideAxiomProbe"]["exitCode"] == 0
    assert receipt["kernelExport"]["recordCount"] == 72
    assert receipt["statementComparison"]["freshCheckExitCode"] == 0
    stored = receipt["statementComparison"]["storedEntry"]
    assert stored["deklarationen"] == 21 and stored["abweichungen"] == []
    assert stored["korrekturarten"] == ["Beweis"]
    korrektur_entry = receipt["strictReplayReference"]["korrekturEntry"]
    assert korrektur_entry["status"] == "STRENG_NANODA" and korrektur_entry["exit"] == 0
    sister_receipt = json.loads((ROOT / "data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4/receipt.json").read_text(encoding="utf-8"))
    assert sister_receipt["korrekturCrossCheck"]["excerptRecordEqualsKorrekturRecord"] is True
    assert (ROOT / REVIEW_REL).is_file(), "Review-Dokument fehlt"
    target = receipt["kernelExport"]["targetRecord"]
    assert target["name"] == FULL_NAME and target["kind"] == "def"
    pinned = [json.loads(line) for line in (ROOT / KERNEL_REL).read_text(encoding="utf-8").splitlines()
              if line.startswith("{")]
    assert len(pinned) == 1 and pinned[0] == target, "gepinnter Record != Receipt-Zielrecord"

    # --- Datensatz (C1-Stand, publicEvidence null) ---
    evidence_entries = {}
    for field in EVIDENCE_FILES:
        rel = f"{EVIDENCE_DIR}/{EVIDENCE_FILE_NAMES[field]}"
        entry = {"path": rel, "sha256": sha(ROOT / rel)}
        if field == "wholeFileCompileLog":
            entry["note"] = ("Frischer Ganzdatei-Compile dieser Korrekturfassung bei beweise@b5b44c4 "
                             "mit -DwarningAsError=true: Exit 0; enthaelt die 7 eigenen "
                             "#print-axioms-Ausgaben der Datei (alle nur Standardaxiome).")
        elif field == "axiomProbeModuleWideLog":
            entry["note"] = ("Modulweite Probe ueber alle 20 per Source-Parsing geparsten "
                             "Deklarationen (Ziel TotDeriv.a3closed voran, "
                             "Vollstaendigkeits-Assertion): kein sorryAx.")
        elif field == "kernelExportLog":
            entry["note"] = ("Ganzdatei-Kernel-Export (trustLevel 0, 72 Records); Ziel-Record "
                             "deep-JSON-gleich (differingKeys: []) mit dem gepinnten "
                             "versionsunabhaengigen Einzelrecord.")
        evidence_entries[field] = entry

    record = {
        "id": UNIT,
        "fullName": FULL_NAME,
        "sourceCommit": SOURCE_COMMIT,
        "sourceHash": PREFIX_HASH,
        "fullSourceSha256": FULL_HASH,
        "kernelEvidence": {
            "path": KERNEL_REL,
            "recordName": FULL_NAME,
            "sha256": sha(ROOT / KERNEL_REL),
            "note": (
                "Versionsunabhaengiger Deklarations-Record, geteilt mit den Items " + SISTER_EIGEN +
                " (eigen/ssz) und " + SISTER_PROJEKTE + " (projekte): die Deklarationszeile "
                "TotDeriv.a3closed ist in allen drei Fassungen byte-identisch (zeilenweiser SHA-256 "
                "c1044cb4…). Fuer DIESE Einheit wurde der Record zusaetzlich frisch aus dem "
                "Ganzdatei-Compile der Korrekturfassung 7d005c89… exportiert (72 Records, "
                "trustLevel 0) und als deep-JSON-gleich (differingKeys: []) mit dem gepinnten "
                "Einzelrecord assertiert: kind=def, elaborierter Typ Real → Real → Real → Real → "
                "Real, Wertterm woertlich die Quellformel, typeDeps [Real], Axiome transitiv nur "
                "propext/Classical.choice/Quot.sound; die ._proof_1-Eintraege sind auto-generierte "
                "OfNat-Literal-Hilfslemmata, keine fachliche Abhaengigkeit. Namenskollision "
                "transparent: drei Queue-Items teilen den FullName; jede Fassung hat ihren eigenen "
                "Kurationsdatensatz und (fuer die Korrekturfassung) ihre eigene Seite."
            ),
        },
        "replayEvidence": {
            "path": RECEIPT_REL,
            "sha256": sha(ROOT / RECEIPT_REL),
            "note": (
                "Eigens Evidenz-Receipt dieser Korrekturfassung (NICHT geteilt mit den "
                "3195a7bc-Items, deren Receipt einen anderen Dateistand dokumentiert): frischer "
                "Ganzdatei-Compile Exit 0 mit -DwarningAsError=true (Lean v4.35.0-rc4, bei "
                "beweise@b5b44c4), olean-SHA-256 im Receipt; die 7 eigenen #print-axioms-Ausgaben "
                "der Datei im Compile-Log zeigen nur Standardaxiome — die Ableitungs-Theoreme "
                "deriv_a3_prule, deriv_a3_eq_closed, deriv_a3closed_explicit und "
                "deriv_forms_consistent sind in dieser Fassung verifiziert bewiesen (in den "
                "3195a7bc-Fassungen sorryAx-admittiert). Modulweite Axiom-Probe 20/20 ohne sorryAx; "
                "Ganzdatei-Kernel-Export deep-JSON-gleich mit dem gepinnten Record; frischer "
                "STATEMENT_COMPARE_OK (21 Deklarationen, 0 Aussage-Abweichungen gegenueber der "
                "3195a7bc-Originaldatei, Korrekturart ausschliesslich Beweis). Im hash-gepinnten "
                "Volld-Replay ist diese Fassung STRENG_NANODA gefuehrt (Quittung SHA-256 "
                "6c34e772…, Exit 0, 55 Theoreme/nanoda)."
            ),
            **evidence_entries,
        },
        "detailPage": {"path": PAGE_REL, "anchor": "theorem-detail"},
        "proofPlayer": {"path": PAGE_REL, "anchor": "proof-player"},
        "visualization": {"path": PAGE_REL, "anchor": "visualization"},
        "sisterPageNote": (
            "Eigene Seite proofs/totderiv-a3closed-korrektur.html (bewusste Entscheidung, Handover "
            "Abschnitt 6): die Korrekturfassung 7d005c89… kompiliert als Ganzes (Exit 0, "
            "STRENG_NANODA) und ist nicht byte-identisch mit den 3195a7bc-Originalvorlagen, deren "
            "geteilte Seite " + SISTER_PAGE_REL + " den Status 'Gesamtdatei kompiliert nicht' "
            "dokumentiert — eine Anhaengung an diese Seite waere irrefuehrend. Die Schwesterseite "
            "und die publicEvidence der Items " + SISTER_EIGEN + " und " + SISTER_PROJEKTE +
            " bleiben unveraendert gueltig (frisch assertiert). Die eigene Seite verlinkt die "
            "Schwesterseite ausdruecklich und dokumentiert die Namenskollision aller drei Items."
        ),
        "explanation": (
            "a3closed(r,p,F,q) = q·(p·r²/4 − r·F/2) ist die geschlossene Form des zusammengesetzten "
            "Slots a3 der E-067-Slot-Konvention im Modul E067B2A3Derivative (E-067c-B2b), fuer "
            "dieses Item indexiert aus forschung/mathverify-korrektur/Mathverify/"
            "E067B2A3Derivative.lean:101 (Namespace TotDeriv, Domain mathverify; GitHub: "
            "https://github.com/error-wtf/beweise/blob/b5b44c41028742449ac9ce5bdf80b3219718f2b6/"
            "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean#L101; SHA-256 "
            "7d005c89…). Die geschlossene Form macht die Polynomstruktur sichtbar: in r quadratisch "
            "(term1 = p·r²/4), in r und F linear (term2 = r·F/2), insgesamt q-linear. Die "
            "Ring-Identitaet a3 = a3closed ist durch a3_eq_closed (Zeilen 104–106) bewiesen; in "
            "DIESER Korrekturfassung zusaetzlich verifiziert: die totale Ableitung des Slots ueber "
            "den abstrakten Leibniz-Operator TotDeriv — deriv_a3_prule (Weg A, Zeilen 131–155), "
            "deriv_a3_eq_closed (Kernsatz, 159–162), deriv_a3closed_explicit (Weg B, 165–180) und "
            "deriv_forms_consistent (Konsistenz, 183–193). Ehrlicher Status: die Ganzdatei dieser "
            "Fassung kompiliert (Exit 0, -DwarningAsError=true; STRENG_NANODA im hash-gepinnten "
            "Volld-Replay); die 3195a7bc-Originalfassungen kompilieren nicht als Ganzes (deren "
            "Status liegt auf der Schwesterseite)."
        ),
        "derivation": [
            ("Schritt 1 — Slot-Konvention (Zeilen 97–99, Zeile 97 Dokumentationskommentar): "
             "a1(r,q) = −r²·q/2 (Zeile 98) und a4(F,q) = F·q/2 (Zeile 99); q, F, p sind im Modul "
             "freie reelle Parameter (Repo-Konvention q = √(f·h), F = 2−φ nur fuer die konkrete "
             "P5-Kette). a1 ist quadratisch in r und linear in q; a4 linear in F und q."),
            ("Schritt 2 — zusammengesetzter Slot (Zeile 100): a3(r,p,F,q) = −p·a1(r,q)/2 − "
             "r·a4(F,q) kombiniert a1 mit Vorfaktor p und a4 mit Radialfaktor r."),
            ("Schritt 3 — geschlossene Form, Ziel-Deklaration (Zeile 101): a3closed(r,p,F,q) = "
             "q·(p·r²/4 − r·F/2); Zerlegung in term1 = p·r²/4 (quadratisch in r, linear in p) und "
             "term2 = r·F/2 (linear in r und F), Klammer mit q skaliert. Explorer, Term-Balken und "
             "Kurven-Plot der Seite zeigen genau diese Zerlegung mit veraenderbaren Parametern."),
            ("Schritt 4 — Ring-Identitaet (Theorem a3_eq_closed, Zeilen 104–106): simp only "
             "[a3, a1, a4, a3closed] entfaltet die Slot-Definitionen, ring normalisiert beide "
             "Seiten zu demselben Polynom p·r²·q/4 − r·F·q/2; damit a3 = a3closed allgemein ueber "
             "ℝ⁴ bewiesen. In dieser Fassung verifiziert (Ganzdatei-Compile Exit 0)."),
            ("Schritt 5 — Weg A (Theorem deriv_a3_prule, Zeilen 131–155): die totale Ableitung "
             "des zusammengesetzten Slots ueber den abstrakten Leibniz-Operator TotDeriv expandiert "
             "zu D(a3) = −(D p·a1 + p·D(a1))/2 − (D r·a4 + r·D(a4)); Beweis ueber die "
             "Operator-Axiome hmul, hadd, const_mul, div_two, neg_one. In dieser Fassung "
             "verifiziert bewiesen (in den 3195a7bc-Fassungen sorryAx-admittiert); das "
             "Ableitungs-Labor der Seite rechnet Weg A mit veraenderbaren Parametern nach."),
            ("Schritt 6 — Weg B (Theoreme deriv_a3_eq_closed, Zeilen 159–162, und "
             "deriv_a3closed_explicit, Zeilen 165–180): der Kernsatz zeigt D(a3) = D(a3closed) "
             "durch Umschreiben mit a3_eq_closed; die explizite Expansion liefert D(a3closed) = "
             "D q·(p·r²/4 − r·F/2) + q·(D p·r²/4 + p·r·D r/2 − D F·r/2 − F·D r/2) unter "
             "Verwendung der Hilfslemmata deriv_scale_q1/deriv_scale_q2. In dieser Fassung "
             "verifiziert; das Ableitungs-Labor rechnet Weg B nach."),
            ("Schritt 7 — Konsistenz und Kernel-Fakten (Theorem deriv_forms_consistent, Zeilen "
             "183–193): Weg A = Weg B durch Umschreiben der drei vorherigen Theoreme — in dieser "
             "Fassung verifiziert, im Ableitungs-Labor als exakt verschwindende Differenz sichtbar "
             "(bei dyadischen Slider-Werten). Kernel-Record (trustLevel 0): kind=def, Typ "
             "ℝ→ℝ→ℝ→ℝ→ℝ, Wertterm woertlich die Quellformel, Axiome transitiv nur "
             "propext/Classical.choice/Quot.sound; Record deep-JSON-gleich mit dem gepinnten "
             "versionsunabhaengigen Record. Ganzdatei-Status: Exit 0 mit -DwarningAsError=true, "
             "STRENG_NANODA im hash-gepinnten Volld-Replay. Scope: mathematische Definition samt "
             "Ring- und Ableitungsidentitaeten — keine physikalische Uhrenselektion."),
        ],
        "derivationVerified": True,
        "review": {
            "status": "verified",
            "reviewer": (
                "a3closed-korrektur-math-review + a3closed-korrektur-fitness-review "
                "(unabhaengige mathematische bzw. Fitness-/Ehrlichkeits-Read-only-Subagenten "
                "dieser Einheit); Befunde eingearbeitet, dokumentiert in " + REVIEW_REL
            ),
            "evidence": REVIEW_REL,
        },
        "scopeNote": (
            "Abstrakte algebraische Definition samt Ring-Identitaet und (in dieser "
            "Korrekturfassung verifizierten) Ableitungsidentitaeten ueber einem abstrakten "
            "Leibniz-Operator im mathverify-Zweig E-067c-B2b, indexiert aus "
            "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean (7d005c89…). Die "
            "Ganzdatei dieser Fassung kompiliert (Exit 0, -DwarningAsError=true) und ist im "
            "hash-gepinnten Volld-Replay STRENG_NANODA; die Ableitungs-Theoreme sind hier "
            "verifiziert bewiesen, in den 3195a7bc-Originalfassungen dagegen sorryAx-admittiert "
            "(deren Status: Schwesterseite " + SISTER_PAGE_REL + "). Das Ableitungs-Labor der "
            "Seite instanziiert D als polynomiale Ableitung linearer Parameterfunktionen — eine "
            "Veranschaulichung, kein zusaetzlicher formaler Beweis. Keine physikalische "
            "Uhrenselektion oder Metrik-Aussage."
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
