# endpoint_C_positive – Evidenz-scope

- `preliminary-type-mismatch/` preserviert den ersten Preliminary-Lauf: Compile und Export waren Exit 0, das Skript scheiterte anschließend am nicht byte-identischen Audit-Typstring. Es gibt bewusst keinen offiziellen Report.
- `preliminary-pin-creation/` ist der vollständige Pin-Erstellungslauf mit `recordEqualsPin=false`; er ist **keine offizielle Reproduktions-Evidenz**. Sein Raw-Log ist byte-identisch mit dem Fehllauf-Rohlog.
- Erst nach Inspektion dieses Records wurden exakter Kernel-Normalform-Typ, Axiome, **32 typeDeps/233 proofDeps**, erforderliche direkte Positivitäts-/Linarith-Komponenten und verbotene Selbst-/Schwester-/Exp-/Log-Abhängigkeiten in `reproduction-inputs.json` eingefroren. Der Pin wurde aus `target.jsonl` kopiert.
- Erst danach entstehen `run1/` und `run2/` als offizielle Läufe. Vorhandene Modul-Audits bleiben Vorbasis, aber keine individuelle Portal-Kuration oder dependency-tragender Kernel-Pin.

Es werden kein RH-Vollbeweis, keine empirische Validierung und keine externe Drittprüfung behauptet.

## Offizielle Läufe abgeschlossen

- Ziel: `run1/` und `run2/` byte-identisch, Report SHA-256 `5bebb0d6a963ca127203ea94bd467936789973eb16d53f1efd3538a1e5cceeaa`, `recordEqualsPin=true`, 2/2 Records, Ziel-voran-Probe 2/2 ohne `sorryAx`, Exit 0/0/0.
- Kontrollen: finale `negative-controls/run1/` und `run2/` byte-identisch, Report SHA-256 `499cc0d03f6df72520b1147c0655cbd3c5fcf7196949b4dbd30b1b8aeb5a3e61`, 15/15 ohne `sorryAx`.
- Historie: `history-verification.json`; Receipt: `receipt.json`. Die Inputs bleiben die vor den jeweiligen offiziellen Läufen eingefrorenen Bytes und werden nicht nachträglich auf „complete“ umgeschrieben.
