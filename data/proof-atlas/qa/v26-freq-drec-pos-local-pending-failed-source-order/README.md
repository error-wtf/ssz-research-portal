# Preserved failed local pending QA — drec_pos-fca6caf990

Erster Lauf: **173/174 Checks**, einziger Fehlschlag `source hash and target lines`.
Die QA-Erwartung enthielt noch die Argumentreihenfolge aus der Gamma-Vorlage:
`div_pos (fSum_pos R) (by linarith [R.hf0])`. Die tatsächliche Quelle und die Seite
verwenden korrekt `div_pos (by linarith [R.hf0]) (fSum_pos R)`.

Report-SHA-256: `3d098afcb83f232fdb2bfc53c3ace27ff8641480b9707fd1ae8481c214011b66`.
Korrigiert wurde ausschließlich `scripts/qa_v26_freq_drec_pos_page.py`; Seite, Builder,
Mathematik, Fixed Inputs und Evidenz blieben unverändert. Der vollständige Wiederholungslauf
unter `../v26-freq-drec-pos-local-pending/` bestand 174/174. Dieser Fehlbericht bleibt
als Falsification-First-Prozessbeleg versioniert.
