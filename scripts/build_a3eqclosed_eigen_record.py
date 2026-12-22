#!/usr/bin/env python3
"""Build curation record data/proof-atlas/curation/a3_eq_closed-511415a241.json
(eigen/ssz-Anhaengung an die geteilte Seite proofs/totderiv-a3-eq-closed-3195a7bc.html,
Muster a1-cc72d70ee8). Textbausteine werden aus dem Schwester-Datensatz
a3_eq_closed-23777376cc adaptiert; alle Hash-Pins frisch verifiziert.

Usage: build_a3eqclosed_eigen_record.py BEWEISE_REPO [OUT_JSON]
  BEWEISE_REPO Pfad zum beweise-Repository (Pflicht, kein Default)
  OUT_JSON     optionale Ausgabe abseits des Standardpfads (Reproduzierbarkeits-Check)
  Portal-Wurzel wird aus der Skriptposition abgeleitet (Parent von scripts/).
"""
import hashlib
import json
import pathlib
import subprocess
import sys

if len(sys.argv) < 2:
    sys.exit(__doc__)
BEWEISE = pathlib.Path(sys.argv[1])
PORTAL = pathlib.Path(__file__).resolve().parent.parent
with open(PORTAL / "data/proof-atlas/curation/a3_eq_closed-23777376cc.json", encoding="utf-8") as f:
    SISTER = json.load(f)

def sha(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()

# ---- frische Verifikationen (assertiert, nicht angenommen) ----
eigen = BEWEISE / "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
proj = BEWEISE / "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
FULL = "3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a"
assert sha(eigen) == FULL, "eigen/ssz Hash mismatch"
assert sha(proj) == FULL, "projekte Hash mismatch"
assert eigen.read_bytes() == proj.read_bytes(), "cmp byte-identity failed"
diff = subprocess.run(["git", "-C", str(BEWEISE), "diff", "91657a9", "HEAD", "--",
                       "eigen/ssz/Mathverify/E067B2A3Derivative.lean"],
                      capture_output=True, text=True, check=False)
assert diff.stdout == "", "file changed since 91657a9!"
lines = eigen.read_text(encoding="utf-8").splitlines()
assert lines[104].startswith("theorem a3_eq_closed (r p F q : ℝ)"), lines[104]
assert lines[105].strip() == "simp only [a3, a1, a4, a3closed]"
assert lines[106].strip() == "ring"
theorem_line_sha = hashlib.sha256(lines[104].encode("utf-8")).hexdigest()
assert theorem_line_sha == "642b6ce0ae0b0d7a9e804ede43994c9f70c55947f151809cc9c1842accc8aa62"

# Shared-Evidenz-Pins frisch verifizieren
re_ = SISTER["replayEvidence"]
assert sha(PORTAL / re_["path"]) == re_["sha256"]
for k, v in re_.items():
    if isinstance(v, dict):
        assert sha(PORTAL / v["path"]) == v["sha256"], k
ke = SISTER["kernelEvidence"]
assert sha(PORTAL / ke["path"]) == ke["sha256"]
page = PORTAL / "proofs/totderiv-a3-eq-closed-3195a7bc.html"
PAGE_SHA = sha(page)
assert PAGE_SHA == "2879148fb7d9c7879af48510a058937196791ec0ee4ad19030a9a4815303e05a"
page_txt = page.read_text(encoding="utf-8")
assert "a3_eq_closed-511415a241" in page_txt and "eigen/ssz" in page_txt
print("ALLE_FRISCHEN_VERIFIKATIONEN_OK page_sha=" + PAGE_SHA[:12])

OLD_PATH = "projekte/mathverify/Mathverify/E067B2A3Derivative.lean"
NEW_PATH = "eigen/ssz/Mathverify/E067B2A3Derivative.lean"
COMMIT = "91657a998625fdf77502494b60793dad094ee4cc"

def swap(t):
    return t.replace(OLD_PATH, NEW_PATH)

# ---- explanation: Schwester-Text adaptiert ----
expl = swap(SISTER["explanation"])
expl = expl.replace(
    "byte-identisch mit der eigen/ssz-Fassung (Item a3_eq_closed-511415a241, spaetere Anhaengung an diese Seite vorbereitet)",
    "byte-identisch mit der projekte-Fassung (Item a3_eq_closed-23777376cc), mit der die geteilte Forschungsseite proofs/totderiv-a3-eq-closed-3195a7bc.html kuratiert wurde (dort sind beide Pfade und beide Queue-Items dokumentiert)")
expl = expl.replace(
    "SHA-256 3195a7bc…)",
    "SHA-256 3195a7bc…; bei aktuellem main b5b44c4 frisch byte-identisch verifiziert (git diff 91657a9..b5b44c4 fuer diese Datei leer))")
assert NEW_PATH in expl and "a3_eq_closed-23777376cc" in expl and "b5b44c4" in expl

# ---- derivation: Schwester-Schritte adaptiert (Zeilennummern identisch) ----
deriv = []
for i, s in enumerate(SISTER["derivation"]):
    s = swap(s)
    if i == 0:
        s = ("Geteilte Herleitung mit Item a3_eq_closed-23777376cc (projekte), da die Quelldatei per cmp "
             "byte-identisch ist (beide SHA-256 3195a7bc…060a; frisch verifiziert, auch gegen aktuell main "
             "b5b44c4 unveraendert) — Zeilennummern und Beweisskript sind daher identisch. ") + s
    deriv.append(s)
assert all(NEW_PATH in s or i > 0 for i, s in enumerate(deriv))

# ---- scopeNote adaptiert ----
scope = swap(SISTER["scopeNote"])
scope = scope.replace(
    "Kuratiert wird das Theorem TotDeriv.a3_eq_closed so, wie es aus eigen/ssz/Mathverify/E067B2A3Derivative.lean (3195a7bc…) indexiert wurde; diese Datei ist per cmp byte-identisch mit der eigen/ssz-Fassung (Item a3_eq_closed-511415a241, spaetere Anhaengung an diese Seite vorbereitet).",
    "Kuratiert wird das Theorem TotDeriv.a3_eq_closed so, wie es aus eigen/ssz/Mathverify/E067B2A3Derivative.lean (3195a7bc…) indexiert wurde; diese Datei ist per cmp byte-identisch mit der projekte-Fassung (Item a3_eq_closed-23777376cc), mit der die Forschungsseite proofs/totderiv-a3-eq-closed-3195a7bc.html geteilt wird (dort beide Pfade und beide Queue-Items dokumentiert; Seite unveraendert, publicEvidence-Hash der Schwester 2879148f… bleibt gueltig).")
assert "a3_eq_closed-23777376cc" in scope and NEW_PATH in scope

record = {
    "id": "a3_eq_closed-511415a241",
    "fullName": "TotDeriv.a3_eq_closed",
    "sourceCommit": COMMIT,
    "sourceHash": "3195a7bce959c8f5",
    "fullSourceSha256": FULL,
    "kernelEvidence": {
        "path": ke["path"],
        "recordName": ke["recordName"],
        "sha256": ke["sha256"],
        "note": ("Versionsunabhaengiger Deklarations-Record (Kind 'theorem'; Theoremzeile und Beweisskript in allen "
                 "drei Dateifassungen byte-identisch, Theorem-Line-SHA-256 642b6ce0… im Receipt, frisch nachgerechnet). "
                 "Elaborierter Typ wörtlich '∀ (r p F q : Real), Eq (TotDeriv.a3 r p F q) (TotDeriv.a3closed r p F q)', "
                 "typeDeps [Real, Eq, TotDeriv.a3, TotDeriv.a3closed], proofDeps u. a. TotDeriv.a3, TotDeriv.a3closed, "
                 "TotDeriv.a1._proof_1, TotDeriv.a3closed._proof_1 und Ring-Taktik-Maschinerie (Mathlib.Tactic.Ring…), "
                 "Axiome nur propext/Classical.choice/Quot.sound. Der Record wurde aus einem frischen Ganz-Compile der "
                 "Korrekturfassung 7d005c89… (exit 0) exportiert und gepinnt; der aus dem Minimal-Auszug der "
                 "byte-identischen 3195a7bc-Fassung (mit Theorem und intaktem Beweis, exit 0) exportierte Record ist "
                 "deep-JSON-gleich (assertiert, Konvention im Receipt). Geteilt mit Item a3_eq_closed-23777376cc "
                 "(projekte, byte-identische Datei); die Kernel-Felder dieses Items ruhen auf diesem Record via exaktem "
                 "FullName-Abgleich. Namenskollision transparent: drei Queue-Items teilen den FullName "
                 "(a3_eq_closed-23777376cc projekte, a3_eq_closed-511415a241 dieses eigen/ssz-Item, "
                 "a3_eq_closed-3ed4f27a86 Korrekturfassung 7d005c89…, Zeile 104 dort).")
    },
    "replayEvidence": dict(re_, note=(
        "Dieselbe byte-identische Dateifassung wie bei Item a3_eq_closed-23777376cc (eigen/ssz/Mathverify/"
        "E067B2A3Derivative.lean per cmp byte-identisch mit projekte/mathverify/E067B2A3Derivative.lean, beide "
        "SHA-256 3195a7bc…060a; frisch verifiziert, auch gegen aktuell main b5b44c4 — git diff 91657a9..b5b44c4 "
        "fuer diese Datei leer): frischer Compile der Gesamtdatei scheitert dokumentiert (exit 1, genau 9 Fehler in "
        "Zeilen 78/80/88/116/128/131/151/168/186, ausschliesslich in ANDEREN Theorem-Beweisskripten, keiner in "
        "105-109); die #print-axioms-Fehlerrecovery-Ausgabe zeigt fuer TotDeriv.a3_eq_closed nur Standardaxiome "
        "(kein sorryAx); der Minimal-Auszug MIT Theorem und vollstaendigem Beweisskript (Zeilen 1, 21-28, 98-107, 189) "
        "kompiliert fehlerfrei (exit 0) — ein echter deklarationsbezogener Compile aus dieser Fassung; Auszug-"
        "#print-axioms-Probe ohne sorryAx; Kernel-Record (Kind 'theorem', trustLevel 0) deep-JSON-gleich mit dem "
        "gepinnten Einzelrecord; Aussagen-Abgleich frisch STATEMENT_COMPARE_OK (21 Deklarationen, 0 Abweichungen, "
        "nur Beweis-Korrektur). Im strengen Replay ist diese Fassung nur VORLAGE_GEPRUEFT; die Korrekturfassung "
        "7d005c89… ist dort STRENG_NANODA (exit 0). Es wird kein Compile-, Replay- oder Nanoda-Erfolg fuer die "
        "GESAMTDATEI 3195a7bc behauptet; die positive Evidenz ruht auf dem Minimal-Auszug mit dem intakten "
        "Theorem-Beweis. Evidenz geteilt mit a3_eq_closed-23777376cc (Shared-Artifact, da die Datei byte-identisch "
        "ist; cmp frisch verifiziert).")),
    "detailPage": {"path": "proofs/totderiv-a3-eq-closed-3195a7bc.html", "anchor": "theorem-detail"},
    "proofPlayer": {"path": "proofs/totderiv-a3-eq-closed-3195a7bc.html", "anchor": "proof-player"},
    "visualization": {"path": "proofs/totderiv-a3-eq-closed-3195a7bc.html", "anchor": "visualization"},
    "sharedPageNote": ("Geteilte Seite mit Item a3_eq_closed-23777376cc: eigen/ssz/Mathverify/E067B2A3Derivative.lean "
                       "ist per cmp byte-identisch mit projekte/mathverify/Mathverify/E067B2A3Derivative.lean (beide "
                       "SHA-256 3195a7bc…060a; frisch verifiziert, auch gegen aktuell main b5b44c4 unveraendert), "
                       "deshalb ist die individuelle Forschungsseite der projekte-Einheit fuer dieses Item inhaltlich "
                       "vollstaendig zutreffend — gleiche Zeile 105, gleiches Beweisskript, gleiche Mathematik. Die "
                       "Seite dokumentiert beide Pfade und beide Queue-Items bereits ausdruecklich (Header 'Byte-"
                       "identische Kopie derselben Dateifassung: eigen/ssz/… (Queue-Item a3_eq_closed-511415a241)'). "
                       "Es wurde bewusst KEINE zweite Seite mit identischem Inhalt erzeugt und die Seite NICHT "
                       "veraendert (ihr publicEvidence-Hash 2879148f… der Schwester-Einheit bleibt gueltig). Die "
                       "eigen/ssz-spezifische Identifikation (Pfad, Zeile 105, GitHub-URL) steht in diesem Datensatz "
                       "(explanation/scopeNote). Die Wiederverwendung wurde unabhaengig reviewt (siehe review.evidence)."),
    "explanation": expl,
    "derivation": deriv,
    "derivationVerified": True,
    "review": {
        "status": "verified",
        "reviewer": ("a3eqclosed-eigen-ssz-math-review + a3eqclosed-eigen-ssz-fitness-review (unabhaengige "
                     "mathematische bzw. Fitness-/Ehrlichkeits-Read-only-Subagenten dieser Einheit); Befunde "
                     "eingearbeitet, dokumentiert in data/proof-atlas/review/totderiv-a3-eq-closed-3195a7bc-eigen-ssz.md"),
        "evidence": "data/proof-atlas/review/totderiv-a3-eq-closed-3195a7bc-eigen-ssz.md"
    },
    "scopeNote": scope,
    "publicEvidence": None
}

out = (pathlib.Path(sys.argv[2]) if len(sys.argv) > 2
       else PORTAL / "data/proof-atlas/curation/a3_eq_closed-511415a241.json")
out.write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print("WROTE", out, out.stat().st_size, "bytes")
print("sha256", sha(out))
