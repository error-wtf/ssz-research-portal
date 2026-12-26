# Unabhängige Lean-Kontrollen

15 Kontrolltheoreme importieren ausschließlich Mathlib und referenzieren weder das Zieltheorem noch `exp_bound_small`, `Real.exp` oder `Real.log`. Sie prüfen vier exakte Zahlenbeispiele, α-Vorzeicheninvarianz, beide positive Summanden, den schwächeren Hypothesensatz `m≠β ∧ p₀>0`, ein negatives p₀-Gegenbeispiel, den Fall β≤0 mit zweitem Summanden 0, totalisierte Division bei p₀=0 und m=β sowie eine separat hergeleitete stärkere untere Schranke.

`preliminary-noncomputable-failure.log` preserviert den ersten Compile-Fehllauf; nach `noncomputable def` für die beiden reellen Kontrolldefinitionen sind Preliminary-Compile und 15/15-Axiomprobe erfolgreich. Erst danach wurden die Inputs eingefroren und `run1/`/`run2/` als offizielle Läufe gestartet.

Die ersten Lauf-Kandidaten vor der Public-Hygiene-Sanitisierung liegen unter `superseded-prepublic-hygiene/` und sind nicht als finale Evidenz gekennzeichnet.
