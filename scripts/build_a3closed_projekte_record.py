#!/usr/bin/env python3
"""Baut den Kurationsdatensatz fuer die projekte-Anhaengung a3closed-48a02cfd15
(TotDeriv.a3closed, projekte/mathverify/Mathverify/E067B2A3Derivative.lean,
3195a7bc-Fassung) nach dem Anhaengungs-Muster der Einheit a3_eq_closed-511415a241
(Handover Abschnitt 2e).

Die Quelldatei ist per cmp byte-identisch mit eigen/ssz/Mathverify/
E067B2A3Derivative.lean (Item a3closed-1122fca9d3, Einheit 2g); die individuelle
Seite proofs/totderiv-a3closed.html dokumentiert beide Pfade und beide
Queue-Items bereits ausdruecklich und wird NICHT veraendert (ihr
publicEvidence-Hash der Schwester-Einheit bleibt gueltig). Geteilte Evidenz:
Receipt und Kernel-Export der Schwester-Einheit, Teilung durch cmp-Byte-Identitaet
begruendet und hier transparent dokumentiert.

Der Builder ist parametrisiert (Portal-Wurzel aus der Skriptposition, optionales
--out) und enthaelt keine absoluten Pfade; er fuehrt alle Frisch-Verifikationen
aus (git-HEAD, cmp, deklarations-Pins, Claim, Seiten-Anker, Schwester-Pins) und
schreibt den Datensatz im C1-Stand (publicEvidence null; die Registration erfolgt
in C2 mit sharedWith).

Usage: python3 scripts/build_a3closed_projekte_record.py [--out RELPATH]
Run as user error."""

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
UNIT = "a3closed-48a02cfd15"
SISTER = "a3closed-1122fca9d3"
FULL_NAME = "TotDeriv.a3closed"
PAGE_REL = "proofs/totderiv-a3closed.html"
PAGE_SHA = "2ca2f098936f876ccf041f816baa39f4ca4e952761d8d5c48fc7ab7e819e636b"
SOURCE_COMMIT = "b5b44c41028742449ac9ce5bdf80b3219718f2b6"
PROJEKT_REL = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
EIGEN_REL = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
PREFIX_HASH = "3195a7bce959c8f5"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl"
RECEIPT_REL = "data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4/receipt.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a3closed-projekte.md"
EVIDENCE_DIR = "data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4"
SIGNATURE = "noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)"

EVIDENCE_FILES = [
    "compileAttemptLog", "minimalExcerptCompileLog", "excerptKernelExportLog",
    "excerptAxiomProbeLog", "korrekturCompileLog", "korrekturKernelExportLog",
    "korrekturAxiomProbeLog", "strictReplayExcerpt", "statementComparisonEntry",
    "statementComparisonCheckLog",
]
EVIDENCE_FILE_NAMES = {
    "compileAttemptLog": "compile-attempt-E067B2A3Derivative.log",
    "minimalExcerptCompileLog": "minimal-excerpt-compile-E067B2A3Derivative.log",
    "excerptKernelExportLog": "minimal-excerpt-kernel-export.raw.log",
    "excerptAxiomProbeLog": "axiom-probe-excerpt-a3closed.log",
    "korrekturCompileLog": "korrektur-compile-E067B2A3Derivative.log",
    "korrekturKernelExportLog": "korrektur-kernel-export.raw.log",
    "korrekturAxiomProbeLog": "axiom-probe-korrektur-a3closed.log",
    "strictReplayExcerpt": "strict-replay-quittung-excerpt.json",
    "statementComparisonEntry": "statement-comparison-entry.json",
    "statementComparisonCheckLog": "compare-statements-check.log",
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default=f"data/proof-atlas/curation/{UNIT}.json")
    args = parser.parse_args()

    # --- Frisch-Verifikationen ---
    head = subprocess.check_output(
        ["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    assert head == SOURCE_COMMIT, head

    projekt_bytes = (REPO / PROJEKT_REL).read_bytes()
    eigen_bytes = (REPO / EIGEN_REL).read_bytes()
    assert projekt_bytes == eigen_bytes, "cmp: projekte != eigen/ssz"
    assert sha(REPO / PROJEKT_REL) == FULL_HASH
    src_lines = projekt_bytes.decode("utf-8").splitlines()
    assert len(src_lines) == 197
    assert src_lines[101] == SIGNATURE, src_lines[101]

    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))
    decl = find_decl(domain, UNIT)
    assert decl, "Deklaration nicht im Domain-Index"
    assert decl["file"] == PROJEKT_REL and decl["line"] == 102
    assert decl["fullName"] == FULL_NAME and decl["kind"] == "def"
    assert decl["sha256"] == PREFIX_HASH and decl["fullSourceSha256"] == FULL_HASH
    assert decl["commit"] == "b5b44c4"

    worker = json.loads((ROOT / "data/proof-atlas/worker-state.json").read_text(encoding="utf-8"))
    assert (worker.get("active") or {}).get("id") == UNIT, worker.get("active")

    page_path = ROOT / PAGE_REL
    assert sha(page_path) == PAGE_SHA, "Seite veraendert — Anhaengung ohne Seitenaenderung geplant"
    page_text = page_path.read_text(encoding="utf-8")
    for anchor in ["theorem-detail", "proof-player", "visualization"]:
        assert f'id="{anchor}"' in page_text, anchor
    assert PROJEKT_REL in page_text, "Seite dokumentiert den projekte-Pfad nicht"
    assert UNIT in page_text, "Seite dokumentiert dieses Queue-Item nicht"
    assert SISTER in page_text, "Seite dokumentiert das Schwester-Item nicht"

    sister = json.loads((ROOT / f"data/proof-atlas/curation/{SISTER}.json").read_text(encoding="utf-8"))
    assert sister["publicEvidence"]["contentSha256"] == PAGE_SHA, "Schwester-publicEvidence veraltet"
    assert sister["fullSourceSha256"] == FULL_HASH

    receipt = json.loads((ROOT / RECEIPT_REL).read_text(encoding="utf-8"))
    assert receipt["unit"] == SISTER and receipt["declaration"] == FULL_NAME
    assert receipt["korrekturCrossCheck"]["excerptRecordEqualsKorrekturRecord"] is True
    target = receipt["minimalExcerpt"]["kernelExport"]["targetRecord"]
    pinned = [json.loads(line) for line in (ROOT / KERNEL_REL).read_text(encoding="utf-8").splitlines()
              if line.startswith("{")]
    assert len(pinned) == 1 and pinned[0] == target, "gepinnter Record != Receipt-Zielrecord"
    assert target["name"] == FULL_NAME and target["kind"] == "def"

    # --- Datensatz (C1-Stand, publicEvidence null) ---
    evidence_entries = {}
    for field in EVIDENCE_FILES:
        rel = f"{EVIDENCE_DIR}/{EVIDENCE_FILE_NAMES[field]}"
        entry = {"path": rel, "sha256": sha(ROOT / rel)}
        if field == "minimalExcerptCompileLog":
            entry["note"] = ("Dokumentierter Minimal-Auszug (Zeilen 1, 21-28, 98-102, 189), Exit 0; "
                             "KEIN Ersatz fuer den Gesamt-Compile. Geteilt mit " + SISTER + ".")
        elif field == "korrekturCompileLog":
            entry["note"] = ("Frischer Ganzdatei-Compile der STRENG_NANODA-Korrekturfassung 7d005c89… "
                             "bei beweise@b5b44c4, Exit 0. Geteilt mit " + SISTER + ".")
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
                "Geteilter versionsunabhaengiger Deklarations-Record mit Item " + SISTER +
                " (eigen/ssz): die Quelldatei projekte/mathverify/Mathverify/E067B2A3Derivative.lean "
                "ist per cmp byte-identisch mit eigen/ssz/Mathverify/E067B2A3Derivative.lean (beide "
                "SHA-256 3195a7bc…060a; frisch verifiziert bei main b5b44c4), deshalb gilt der aus dem "
                "Minimal-Auszug der Schwester-Datei exportierte und mit dem frischen "
                "STRENG_NANODA-Korrektur-Export deep-JSON-gleich assertierte Record TotDeriv.a3closed "
                "(kind=def, elaborierter Typ Real → Real → Real → Real → Real, typeDeps [Real], "
                "Axiome transitiv nur propext/Classical.choice/Quot.sound; die ._proof_1-Eintraege "
                "sind auto-generierte OfNat-Literal-Hilfslemmata, keine fachliche Abhaengigkeit von a1) "
                "fuer diese Deklaration wortgleich. Die Kernel-Felder dieses Items ruhen auf diesem "
                "Record, NICHT auf einem Compile der Gesamtdatei (die an 9 Taktik-Fehlern in "
                "Theorem-Beweisskripten scheitert). Namenskollision transparent: der FullName "
                "TotDeriv.a3closed wird von drei Queue-Items geteilt (a3closed-1122fca9d3 eigen/ssz, "
                "a3closed-48a02cfd15 dieses projekte-Item, a3closed-fada94f6f5 Korrekturfassung "
                "7d005c89…); die Deklarationszeile ist in allen drei Fassungen byte-identisch "
                "(zeilenweiser SHA-256 c1044cb4…)."
            ),
        },
        "replayEvidence": {
            "path": RECEIPT_REL,
            "sha256": sha(ROOT / RECEIPT_REL),
            "note": (
                "Geteiltes Evidenz-Receipt mit Item " + SISTER + " (eigen/ssz): das Receipt dokumentiert "
                "die Datei eigen/ssz/Mathverify/E067B2A3Derivative.lean, die per cmp byte-identisch mit "
                "dieser projekte-Datei ist (frisch verifiziert bei main b5b44c4) — alle dort "
                "dokumentierten Fakten gelten daher wortgleich hier: Gesamtdatei-Compile dokumentiert "
                "exit 1 mit exakt 9 Fehlern (Zeilen 78/80/88/116/128/131/151/168/186, ausschliesslich "
                "in Theorem-Beweisskripten, keiner auf Zeile 102; Log byte-identisch mit dem "
                "projekte-Probe-Log), Minimal-Auszug exit 0, Kernel-Exporte trustLevel 0 mit "
                "deep-JSON-Gleichheit zwischen Excerpt- und Korrektur-Export, Axiom-Proben ohne "
                "sorryAx, frischer STATEMENT_COMPARE_OK, Strict-Replay-Status dieser Fassung nur "
                "VORLAGE_GEPRUEFT (Korrekturfassung 7d005c89… STRENG_NANODA). Es wird kein "
                "Compile-, Replay- oder Nanoda-Erfolg der Gesamtdatei behauptet; die drei "
                "Ableitungs-Theoreme sind in dieser Fassung sorryAx-admittiert, a3_eq_closed "
                "(Zeilen 105-107) ist intakt."
            ),
            **evidence_entries,
        },
        "detailPage": {"path": PAGE_REL, "anchor": "theorem-detail"},
        "proofPlayer": {"path": PAGE_REL, "anchor": "proof-player"},
        "visualization": {"path": PAGE_REL, "anchor": "visualization"},
        "sharedPageNote": (
            "Geteilte Seite mit Item " + SISTER + " (eigen/ssz): "
            "projekte/mathverify/Mathverify/E067B2A3Derivative.lean ist per cmp byte-identisch mit "
            "eigen/ssz/Mathverify/E067B2A3Derivative.lean (beide SHA-256 3195a7bc…060a; frisch "
            "verifiziert bei main b5b44c4), deshalb ist die individuelle Forschungsseite der "
            "eigen/ssz-Einheit fuer dieses Item inhaltlich vollstaendig zutreffend — gleiche Zeile 102, "
            "gleiche Definition, gleiche Mathematik. Die Seite dokumentiert beide Pfade und beide "
            "Queue-Items bereits ausdruecklich (Header: 'Byte-identische Kopie derselben Dateifassung: "
            "projekte/mathverify/… (Queue-Item a3closed-48a02cfd15)' sowie Namenskollision-Absatz mit "
            "allen drei Items). Es wurde bewusst KEINE zweite Seite mit identischem Inhalt erzeugt und "
            "die Seite NICHT veraendert (ihr publicEvidence-Hash 2ca2f098… der Schwester-Einheit "
            "bleibt damit gueltig; frisch assertiert)."
        ),
        "explanation": (
            "a3closed(r,p,F,q) = q·(p·r²/4 − r·F/2) ist die geschlossene Form des zusammengesetzten "
            "Slots a3 der E-067-Slot-Konvention im Modul E067B2A3Derivative (E-067c-B2b), fuer dieses "
            "Item indexiert aus projekte/mathverify/Mathverify/E067B2A3Derivative.lean:102 (Namespace "
            "TotDeriv, Domain mathverify; GitHub: https://github.com/error-wtf/beweise/blob/"
            "b5b44c41028742449ac9ce5bdf80b3219718f2b6/projekte/mathverify/Mathverify/"
            "E067B2A3Derivative.lean#L102; SHA-256 3195a7bc…). Die Datei ist per cmp byte-identisch "
            "mit der eigen/ssz-Fassung (Item " + SISTER + "), deren individuelle Seite "
            "proofs/totderiv-a3closed.html dieses Item mitkuratiert (geteilte Seite, siehe "
            "sharedPageNote); die Deklarationszeile ist in allen drei Fassungen byte-identisch "
            "(zeilenweiser SHA-256 c1044cb4…), sodass der Kernel-Record versionsunabhaengig ist "
            "(deep-JSON-Gleichheit zwischen Excerpt-Export und frischem Export aus der "
            "STRENG_NANODA-Korrekturfassung 7d005c89… assertiert). Die geschlossene Form macht die "
            "Polynomstruktur sichtbar: in r quadratisch (term1 = p·r²/4), in r und F linear "
            "(term2 = r·F/2), insgesamt q-linear; die Ring-Identitaet a3 = a3closed ist durch "
            "a3_eq_closed (Zeilen 105–107, in dieser Fassung intakt) bewiesen. Ehrlicher Status: die "
            "Gesamtdatei dieser Fassung kompiliert nicht (9 Taktik-Fehler in anderen "
            "Theorem-Beweisskripten); die Deklaration selbst elaboriert fehlerfrei (Minimal-Auszug, "
            "Exit 0)."
        ),
        "derivation": [
            ("Geteilte Herleitung mit Item " + SISTER + " (eigen/ssz), da die Quelldatei per cmp "
             "byte-identisch ist (beide SHA-256 3195a7bc…060a; frisch verifiziert bei main b5b44c4): "
             "alle sechs Schritte der Schwester-Einheit gelten wortgleich fuer diese projekte-Datei. "
             "Schritt 1 — Slot-Konvention (projekte/mathverify/Mathverify/E067B2A3Derivative.lean:"
             "99-100; Zeile 98 ist der Dokumentationskommentar): a1(r,q) = −r²·q/2 und a4(F,q) = F·q/2; q, F, p sind im Modul freie reelle "
             "Parameter (Repo-Konvention q = √(f·h), F = 2−φ nur fuer die konkrete P5-Kette)."),
            ("Schritt 2 — zusammengesetzter Slot (Zeile 101): a3(r,p,F,q) = −p·a1(r,q)/2 − r·a4(F,q); "
             "kombiniert a1 mit Vorfaktor p und a4 mit Radialfaktor r."),
            ("Schritt 3 — Ziel-Deklaration geschlossene Form (Zeile 102): a3closed(r,p,F,q) = "
             "q·(p·r²/4 − r·F/2); Zerlegung in term1 = p·r²/4 (quadratisch in r, linear in p) und "
             "term2 = r·F/2 (linear in r und F), Klammer mit q skaliert."),
            ("Schritt 4 — Einsetzen (Herleitung von a3_eq_closed, simp only [a3, a1, a4, a3closed], "
             "Zeilen 105-106): a3 = −p·(−r²·q/2)/2 − r·(F·q/2); die Slot-Definitionen werden durch "
             "ihre Rümpfe ersetzt."),
            ("Schritt 5 — Ring-Normalform (ring, Zeile 107): beide Seiten normalisieren zu demselben "
             "Polynom p·r²·q/4 − r·F·q/2 = q·(p·r²/4 − r·F/2); damit a3 = a3closed allgemein ueber "
             "ℝ⁴ bewiesen (Theorem a3_eq_closed, in dieser Fassung intakt: kein Compile-Fehler auf "
             "diesen Zeilen, #print axioms im Fehler-Log nur Standardaxiome)."),
            ("Schritt 6 — Kernel-Fakten und Scope: Kernel-Record (trustLevel 0) kind=def, Typ "
             "ℝ→ℝ→ℝ→ℝ→ℝ, Wertterm woertlich die Quellformel (#print-verifiziert), Axiome nur "
             "propext/Classical.choice/Quot.sound (transitiv, kein sorryAx); Record versionsunabhaengig "
             "(deep-JSON-gleich mit frischem Export aus der STRENG_NANODA-Korrekturfassung 7d005c89…); "
             "Gesamtdatei dieser Fassung kompiliert nicht (9 Fehler in anderen Theoremen), die "
             "Ableitungs-Theoreme ueber a3closed sind hier sorryAx-admittiert — kein Compile-Erfolg "
             "der Gesamtdatei und keine physikalische Aussage behauptet."),
        ],
        "derivationVerified": True,
        "review": {
            "status": "verified",
            "reviewer": (
                "a3closed-projekte-math-review + a3closed-projekte-fitness-review (unabhaengige "
                "mathematische bzw. Fitness-/Ehrlichkeits-Read-only-Subagenten dieser Einheit); "
                "Befunde eingearbeitet, dokumentiert in " + REVIEW_REL
            ),
            "evidence": REVIEW_REL,
        },
        "scopeNote": (
            "Abstrakte algebraische Definition samt Ring-Identitaet im mathverify-Zweig E-067c-B2b, "
            "fuer dieses Item indexiert aus projekte/mathverify/Mathverify/E067B2A3Derivative.lean "
            "(3195a7bc…), per cmp byte-identisch mit der eigen/ssz-Fassung (Item " + SISTER + ", "
            "deren Seite proofs/totderiv-a3closed.html dieses Item mitkuratiert). Deren "
            "Gesamt-Compile scheitert an 9 Taktik-Fehlern in Theorem-Beweisskripten (Zeilen "
            "78/80/88/116/128/131/151/168/186) — das wird auf der geteilten Seite ausdruecklich "
            "dokumentiert und nicht als verifiziert ausgegeben. Die Ableitungs-Theoreme ueber "
            "a3closed (deriv_a3_prule, deriv_a3closed_explicit, deriv_forms_consistent) sind in "
            "dieser Fassung sorryAx-admittiert; ihre verifizierten Beweise liegen in der "
            "Korrekturfassung 7d005c89… (STRENG_NANODA). a3_eq_closed (Zeilen 105-107) ist dagegen "
            "in dieser Fassung intakt. Keine physikalische Uhrenselektion oder Metrik-Aussage; "
            "Gegenstand ist eine mathematische Definition samt bewiesener Ring-Identitaet und "
            "versionsunabhaengigen Kernel-Fakten."
        ),
    }

    out = ROOT / args.out
    out.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("WROTE", out)
    print("RECORD_SHA256", sha(out))
    print("PAGE_SHA256", sha(page_path))
    print("KERNEL_SHA256", sha(ROOT / KERNEL_REL))
    print("RECEIPT_SHA256", sha(ROOT / RECEIPT_REL))
    print("CMP_PROJEKT_EQUALS_EIGEN true")
    return 0


if __name__ == "__main__":
    sys.exit(main())
