# Preserved failed local pending QA — ratio_eq-a440f61fa6

Erster Lauf: **163/165 Checks**, zwei Fehlschläge:

1. `math independent formulas agree u=1000000.0`: Der absolute Vergleich mit
   Toleranz 10⁻¹² war für den Frequenzen-Rechenweg zu streng; der beobachtete
   Float-Unterschied betrug etwa 6,1·10⁻⁵ bei ratio=10⁶. Die Toleranz wurde auf
   relative/absolute 10⁻⁹ gesetzt. Die exakten rationalen Tabellenprüfungen
   blieben unverändert und bestanden bereits.
2. `http 200 …/history/0bf3722.DynamicReciprocalFrequencyReconstruction.lean`:
   Die QA erwartete einen Dateinamen aus der älteren Vorlage. Der direkt per
   `git show` erzeugte und in `history-verification.json` gepinnte Snapshot heißt
   korrekt `HEAD.DynamicReciprocalFrequencyReconstruction.lean`; der HTTP-Pfad
   in der QA wurde darauf korrigiert.

Report-SHA-256: `f634b961e743dc27995af2e68f8fc5c3f46f31de1734a5973602d3aae6b47981`.
Seite, Builder, Mathematik, Fixed Inputs und Evidenz blieben unverändert.
Der vollständige Wiederholungslauf unter `../v26-freq-ratio-eq-local-pending/`
bestand 165/165. Dieser Fehlbericht bleibt als Falsification-First-Prozessbeleg
versioniert.
