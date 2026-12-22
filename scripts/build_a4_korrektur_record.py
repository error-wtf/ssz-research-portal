#!/usr/bin/env python3
"""Baut den Kurationsdatensatz fuer die Einheit a4-0d6546b1a1 (TotDeriv.a4,
forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean:99,
Korrekturfassung 7d005c89…).

Eigene Seite proofs/totderiv-a4-korrektur.html (Entscheidung wie Einheit 2i:
Korrekturfassung kompiliert als Ganzes, nicht byte-identisch mit 3195a7bc).
Kernel-Pin totderiv_a4.jsonl aus dem Ganzdatei-Export der Einheit
a3closed-fada94f6f5 extrahiert (Provenienz im Receipt dokumentiert); Modul-Fakten
werden an deren Evidenz referenziert. KEINE Record-Gleichheit ueber Fassungen
fuer a4 behauptet (anders als a3closed); Namenskollision mit a4-2fa23dbcce /
a4-2ec5c2e4eb transparent.

Parametrisiert (Portal-Wurzel aus Skriptposition, optionales --out), keine
absoluten Pfade; alle Frisch-Verifikationen assertiert; C1-Stand
(publicEvidence null). Usage: python3 scripts/build_a4_korrektur_record.py [--out RELPATH]
Run as user error."""

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parent / "beweise-repo"
UNIT = "a4-0d6546b1a1"
SISTER_KORREKTUR = "a3closed-fada94f6f5"
SISTER_EIGEN = "a4-2fa23dbcce"
SISTER_PROJEKTE = "a4-2ec5c2e4eb"
FULL_NAME = "TotDeriv.a4"
PAGE_REL = "proofs/totderiv-a4-korrektur.html"
PAGE_SHA = "2c887ce14a60382d610df4f527642898fb0e1e82b6ec32bad0cee8fdec4e210b"
SOURCE_COMMIT = "b5b44c41028742449ac9ce5bdf80b3219718f2b6"
SOURCE_REL = "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean"
FULL_HASH = "7d005c8948c1d7ace968862b60d2a80481004121db257f4c82dfaacb8a1771ca"
PREFIX_HASH = "7d005c8948c1d7ac"
KERNEL_REL = "data/proof-atlas/kernel-exports/totderiv_a4.jsonl"
RECEIPT_REL = "data/proof-atlas/evidence/a4_korrektur_7d005c89_b5b44c4/receipt.json"
REVIEW_REL = "data/proof-atlas/review/totderiv-a4-korrektur.md"
EVIDENCE_DIR = "data/proof-atlas/evidence/a4_korrektur_7d005c89_b5b44c4"
MODULE_EVIDENCE_REL = "data/proof-atlas/evidence/a3closed_korrektur_7d005c89_b5b44c4"
SIGNATURE = "noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2"

EVIDENCE_FILES = [
    "whole-file-compile-E067B2A3Derivative.log",
    "axiom-probe-a4.log",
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
    assert head == SOURCE_COMMIT, head

    src_bytes = (REPO / SOURCE_REL).read_bytes()
    assert sha(REPO / SOURCE_REL) == FULL_HASH
    src_lines = src_bytes.decode("utf-8").splitlines()
    assert len(src_lines) == 203, len(src_lines)
    assert src_lines[98] == SIGNATURE, src_lines[98]
    assert src_lines[97] == "noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2"
    assert src_lines[99] == "noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q"

    domain = json.loads((ROOT / "data/proof-atlas/domains/mathverify.json").read_text(encoding="utf-8"))
    decl = find_decl(domain, UNIT)
    assert decl, "Deklaration nicht im Domain-Index"
    assert decl["file"] == SOURCE_REL and decl["line"] == 99, decl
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
    assert UNIT in page_text and SOURCE_REL in page_text
    assert SISTER_EIGEN in page_text and SISTER_PROJEKTE in page_text, "Namenskollision fehlt"
    assert page_text.count('<article class="step') == 5

    receipt = json.loads((ROOT / RECEIPT_REL).read_text(encoding="utf-8"))
    assert receipt["unit"] == UNIT and receipt["declaration"] == FULL_NAME
    assert receipt["freshWholeFileCompile"]["exitCode"] == 0
    assert receipt["declarationAxiomProbe"]["exitCode"] == 0
    assert set(receipt["declarationAxiomProbe"]["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    assert receipt["declarationAxiomProbe"]["noSorryAx"] is True
    assert receipt["kernelPin"]["record"]["name"] == FULL_NAME
    assert receipt["kernelPin"]["record"]["kind"] == "def"
    assert receipt["kernelPin"]["extraction"]["deepJsonEqualAgainstRawLogEntry"] is True
    assert receipt["declarationLine"]["byteIdenticalAcrossVersions"] is True
    assert receipt["moduleLevelEvidence"]["sharedWith"] == SISTER_KORREKTUR
    module_receipt = json.loads((ROOT / MODULE_EVIDENCE_REL / "receipt.json").read_text(encoding="utf-8"))
    assert module_receipt["unit"] == SISTER_KORREKTUR
    assert module_receipt["freshWholeFileCompile"]["exitCode"] == 0
    assert module_receipt["strictReplayReference"]["korrekturEntry"]["status"] == "STRENG_NANODA"
    assert sha(ROOT / MODULE_EVIDENCE_REL / "receipt.json") == receipt["moduleLevelEvidence"]["receiptSha256"]

    assert sha(ROOT / KERNEL_REL) == receipt["kernelPin"]["sha256"], "Pin-SHA != Receipt"
    assert sha(ROOT / EVIDENCE_DIR / "whole-file-compile-E067B2A3Derivative.log") \
        == receipt["freshWholeFileCompile"]["logSha256"], "Compile-Log-SHA != Receipt"
    assert sha(ROOT / EVIDENCE_DIR / "axiom-probe-a4.log") \
        == receipt["declarationAxiomProbe"]["logSha256"], "Probe-Log-SHA != Receipt"
    assert len(receipt["freshWholeFileCompile"]["oleanSha256"]) == 64
    module_compile_log = ROOT / MODULE_EVIDENCE_REL / "whole-file-compile-E067B2A3Derivative.log"
    assert (ROOT / EVIDENCE_DIR / "whole-file-compile-E067B2A3Derivative.log").read_bytes() \
        == module_compile_log.read_bytes(), "Compile-Log nicht byte-identisch mit 2i (Reproduktions-Behauptung)"
    assert receipt["freshWholeFileCompile"]["oleanSha256"] \
        == module_receipt["freshWholeFileCompile"]["oleanSha256"], "olean-SHA nicht identisch mit 2i"
    assert receipt["freshWholeFileCompile"]["logSha256"] \
        == module_receipt["freshWholeFileCompile"]["logSha256"], "Log-SHA nicht identisch mit 2i"
    pin_lines = (ROOT / KERNEL_REL).read_text(encoding="utf-8").splitlines()
    assert pin_lines[0] == "KERNEL_EXPORT_BEGIN" and pin_lines[-1].startswith("KERNEL_EXPORT_END")
    pin_record = json.loads(pin_lines[1])
    assert pin_record == receipt["kernelPin"]["record"], "Pin-Record != Receipt-Record"
    assert pin_record["elaboratedType"] == "Real → Real → Real"
    assert set(pin_record["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    assert (ROOT / REVIEW_REL).is_file(), "Review-Dokument fehlt"
    assert sha(ROOT / RECEIPT_REL) in page_text, "Receipt-SHA nicht auf Seite"
    assert receipt["declarationLine"]["sha256"][:12] in page_text, "Zeilen-SHA nicht auf Seite"
    assert receipt["kernelPin"]["sha256"] in page_text, "Pin-SHA nicht auf Seite"

    evidence_entries = {}
    for fname in EVIDENCE_FILES:
        rel = f"{EVIDENCE_DIR}/{fname}"
        entry = {"path": rel, "sha256": sha(ROOT / rel)}
        if fname.startswith("whole-file-compile"):
            entry["note"] = ("Frischer Ganzdatei-Compile dieser Einheit (Exit 0, "
                             "-DwarningAsError=true); Log byte-identisch mit dem Compile der "
                             "Einheit a3closed-fada94f6f5 (deterministische Reproduktion).")
        else:
            entry["note"] = ("Deklarationsbezogene Axiom-Probe nur fuer TotDeriv.a4 "
                             "(Ziel voran): nur Standardaxiome, kein sorryAx.")
        evidence_entries[fname] = entry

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
                "Deklarations-Kernel-Pin totderiv_a4.jsonl: Record TotDeriv.a4 (kind=def, "
                "elaborierter Typ Real → Real → Real, Wertterm fun F q => F * q / 2, typeDeps "
                "[Real], Axiome transitiv nur propext/Classical.choice/Quot.sound) per exaktem "
                "FullName aus dem Ganzdatei-Kernel-Export der Einheit a3closed-fada94f6f5 "
                "extrahiert (gleiche Quelldatei, gleiches Commit b5b44c4; Export mit trustLevel 0 "
                "dort dokumentiert; deep-JSON-Vergleich gegen den Rohlog-Eintrag assertiert). "
                "proofDeps enthalten TotDeriv.a1._proof_1 — auto-generiertes OfNat-Literal-2-"
                "Hilfslemma, KEINE fachliche Abhaengigkeit von a1. Namenskollision transparent: "
                "drei Queue-Items teilen den FullName (a4-2fa23dbcce eigen/ssz, a4-2ec5c2e4eb "
                "projekte, a4-0d6546b1a1 diese Korrekturfassung); die Deklarationszeile ist in "
                "allen drei Fassungen byte-identisch (Zeilen-SHA 86539368…), steht aber in "
                "Zeile 99 (Korrektur) vs. 100 (3195a7bc). Eine deep-JSON-Gleichheit der Records "
                "ueber Fassungen hinweg wird fuer a4 NICHT behauptet; die Schwester-Items "
                "kuratieren ihre eigenen Fassungen."
            ),
        },
        "replayEvidence": {
            "path": RECEIPT_REL,
            "sha256": sha(ROOT / RECEIPT_REL),
            "note": (
                "Eigenges Evidenz-Receipt dieser Einheit: frischer Ganzdatei-Compile Exit 0 mit "
                "-DwarningAsError=true (Paket-Pins frisch gegen Quittung 6c34e772… verifiziert; "
                "Log und olean byte-identisch mit dem Compile der Einheit a3closed-fada94f6f5 — "
                "deterministische Reproduktion, keine Doppelzaehlung), deklarationsbezogene "
                "Axiom-Probe nur fuer TotDeriv.a4 (Ziel voran, nur Standardaxiome, kein sorryAx), "
                "Kernel-Pin-Extraktion mit deep-JSON-Assert, Deklarationszeilen-Abgleich ueber "
                "alle drei Fassungen (byte-identisch, Zeilen 99/100/100). Modulweite Fakten "
                "(Ganzdatei-Compile mit 7 eigenen #print-Ausgaben, modulweite Probe 20/20, "
                "STATEMENT_COMPARE_OK 21/0, STRENG_NANODA im hash-gepinnten Volld-Replay) werden "
                "ehrlich an die Evidenz der Einheit a3closed-fada94f6f5 referenziert (gleiche "
                "Datei/gleiches Commit), nicht als eigene Neu-Erhebung ausgegeben."
            ),
            **evidence_entries,
            "moduleLevelEvidenceRef": {
                "path": MODULE_EVIDENCE_REL + "/receipt.json",
                "sha256": receipt["moduleLevelEvidence"]["receiptSha256"],
                "sharedWith": SISTER_KORREKTUR,
            },
        },
        "detailPage": {"path": PAGE_REL, "anchor": "theorem-detail"},
        "proofPlayer": {"path": PAGE_REL, "anchor": "proof-player"},
        "visualization": {"path": PAGE_REL, "anchor": "visualization"},
        "sisterPageNote": (
            "Eigene Seite proofs/totderiv-a4-korrektur.html (Entscheidung wie Einheit 2i): die "
            "Korrekturfassung kompiliert als Ganzes (Exit 0) und ist nicht byte-identisch mit den "
            "3195a7bc-Vorlagen. Schwesterseite proofs/totderiv-a3closed-korrektur.html kuratiert "
            "TotDeriv.a3closed aus DERSELBEN Datei (Einheit a3closed-fada94f6f5); dessen "
            "publicEvidence bleibt unveraendert gueltig. Die 3195a7bc-Schwester-Items "
            "a4-2fa23dbcce/a4-2ec5c2e4eb sind eigene künftige Einheiten (deren Fassungen "
            "kompilieren nicht als Ganzes); keine Record-Gleichheit ueber Fassungen fuer a4 "
            "behauptet."
        ),
        "explanation": (
            "a4(F,q) = F·q/2 ist der F-q-Slot der E-067-Slot-Konvention im Modul "
            "E067B2A3Derivative (E-067c-B2b), fuer dieses Item indexiert aus "
            "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean:99 (Namespace "
            "TotDeriv, Domain mathverify; GitHub: https://github.com/error-wtf/beweise/blob/"
            "b5b44c41028742449ac9ce5bdf80b3219718f2b6/forschung/mathverify-korrektur/Mathverify/"
            "E067B2A3Derivative.lean#L99; SHA-256 7d005c89…). Die Definition ist total auf ℝ² "
            "(einziger Nenner: die Konstante 2) und bilinear: linear in F bei festem q und linear "
            "in q bei festem F; Niveaulinien sind Hyperbeln F·q = const (im Bilinear-Explorer "
            "als Farbfläche mit Niveaulinien a4=±1 sichtbar). Im Slot-Kontext geht a4 in a3 "
            "(Zeile 100) mit Radialfaktor r ein und liefert den Term −r·F·q/2; die Ring-Identitaet "
            "a3_eq_closed (Zeilen 104–106) zeigt die Uebereinstimmung mit der geschlossenen Form "
            "a3closed. Ableitungs-Kontext: aus den TotDeriv-Axiomen plus der a4-Definition folgt D(a4) = (D F·q + F·D q)/2 (analog in deriv_scale_q2, Zeilen 120–127, bewiesen); deriv_a3_prule (Zeilen 131–155, in dieser Fassung verifiziert) wendet die Produktregel auf r·a4 an (h2), wobei T.D (a4 F q) unexpandiert bleibt. Das Produktregel-Labor der Seite instanziiert die Formel. Ehrlicher Status: "
            "Ganzdatei kompiliert (Exit 0, -DwarningAsError=true); Modul-Fakten (STRENG_NANODA "
            "u. a.) an die Evidenz der Einheit a3closed-fada94f6f5 referenziert; keine Record-"
            "Gleichheit ueber Fassungen fuer a4 behauptet."
        ),
        "derivation": [
            ("Schritt 1 — Definition (Zeile 99): a4(F,q) = F·q/2; total auf ℝ² (einziger Nenner: "
             "Konstante 2), bilinear in F und q; Niveaulinien a4 = c sind Hyperbeln F·q = 2c."),
            ("Schritt 2 — Slot-Konvention (Zeilen 97–101): a1 = −r²·q/2 (98), a4 = F·q/2 (99), "
             "a3 = −p·a1/2 − r·a4 (100), a3closed = q·(p·r²/4 − r·F/2) (101); r, p, F, q sind im "
             "Modul freie reelle Parameter (Repo-Konvention q = √(f·h), F = 2−φ nur physikalisch "
             "motiviert). a4 koppelt die Parameter F und q und geht in a3 mit Radialfaktor r ein."),
            ("Schritt 3 — Beitrag in a3 und Ring-Identitaet (Theorem a3_eq_closed, Zeilen "
             "104–106): in a3 liefert a4 den Term −r·a4(F,q) = −r·F·q/2; simp only [a3, a1, a4, "
             "a3closed]; ring beweist a3 = a3closed allgemein ueber ℝ⁴ — in der geschlossenen "
             "Form entspricht der a4-Beitrag genau q·(−r·F/2) = −r·F·q/2. Im Explorer als exakt "
             "verschwindende Differenz sichtbar (dyadische Werte, float64-exakt)."),
            ("Schritt 4 — Produktregel-Kontext: in deriv_a3_prule (Zeilen 131–155, in dieser "
             "Fassung verifiziert, in 3195a7bc sorryAx-admittiert) wird die Produktregel auf "
             "r·a4 angewandt (h2, Zeilen 137–138), wobei T.D (a4 F q) auf der rechten Seite "
             "unexpandiert bleibt. Aus den TotDeriv-Axiomen (hmul, div_two) plus der a4-"
             "Definition folgt die Expansion D(a4(F,q)) = (D F·q + F·D q)/2 — analog in "
             "deriv_scale_q2 (Zeilen 120–127, dort fuer r·F/2) bewiesen. Das Produktregel-"
             "Labor der Seite instanziiert diese ableitbare Formel mit veraenderbaren Werten "
             "und Ableitungen (Veranschaulichung, kein zusaetzlicher formaler Beweis)."),
            ("Schritt 5 — Kernel-Fakten und Scope: Pin-Record kind=def, Typ ℝ→ℝ→ℝ, Wertterm "
             "fun F q => F * q / 2, Axiome transitiv nur propext/Classical.choice/Quot.sound; "
             "proofDeps enthalten TotDeriv.a1._proof_1 (OfNat-Literal-2-Hilfslemma, keine "
             "fachliche Abhaengigkeit). Deklarations-Axiom-Probe frisch: nur Standardaxiome. "
             "Ganzdatei: Exit 0 mit -DwarningAsError=true; STRENG_NANODA als Modul-Fakt an die "
             "Evidenz der Einheit a3closed-fada94f6f5 referenziert. Scope: mathematische "
             "Definition samt Slot-Einbettung und Produktregel-Kontext — keine physikalische "
             "Uhrenselektion; keine Record-Gleichheit ueber Fassungen fuer a4 behauptet."),
        ],
        "derivationVerified": True,
        "review": {
            "status": "verified",
            "reviewer": (
                "a4-korrektur-math-review + a4-korrektur-fitness-review (unabhaengige "
                "mathematische bzw. Fitness-/Ehrlichkeits-Read-only-Subagenten dieser Einheit); "
                "Befunde eingearbeitet, dokumentiert in " + REVIEW_REL
            ),
            "evidence": REVIEW_REL,
        },
        "scopeNote": (
            "Abstrakte algebraische Definition (bilineare Form) samt Slot-Einbettung und "
            "Produktregel-Kontext im mathverify-Zweig E-067c-B2b, indexiert aus "
            "forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean (7d005c89…, "
            "Zeile 99). Ganzdatei kompiliert (Exit 0, -DwarningAsError=true, frisch in dieser "
            "Einheit); Modul-Fakten (STRENG_NANODA u. a.) an die Evidenz der Einheit "
            "a3closed-fada94f6f5 referenziert (gleiche Datei/gleiches Commit). Kernel-Pin aus "
            "deren Ganzdatei-Export extrahiert (Provenienz dokumentiert). KEINE Record-Gleichheit "
            "ueber Fassungen fuer a4 behauptet; die 3195a7bc-Schwester-Items a4-2fa23dbcce/"
            "a4-2ec5c2e4eb sind eigene künftige Einheiten. Bilinear-Explorer und "
            "Produktregel-Labor sind Veranschaulichungen, keine zusaetzlichen formalen Beweise. "
            "Keine physikalische Uhrenselektion oder Metrik-Aussage."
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
