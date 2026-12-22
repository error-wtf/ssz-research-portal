# Verbindliche Agentenanweisungen

Vor jeder Forschungs-, Review-, Kurations-, Verifikations- oder Veröffentlichungsaktion ist
[`docs/SCIENTIFIC_INTEGRITY.md`](docs/SCIENTIFIC_INTEGRITY.md) zu lesen und anzuwenden.

- „Fitness“ bedeutet mathematische und methodische Tragfähigkeit, niemals Parameter-Fitting.
- Die acht Prinzipien Zero Fitting, Anti-Circularity, Independent Derivation, Fixed-Input
  Validation, Predictive Validation, No Post-hoc Adjustment, Independent Verification und
  Falsification First sind bei jeder neuen oder geänderten Beweiseinheit einzeln zu prüfen.
- Eingaben, Hashes, Toolchain, Paketrevisionen, Parameter und Akzeptanzkriterien vor der
  Validierung einfrieren. Nachträgliche Änderungen nur als neue, begründete Revision.
- Keine Zielgröße in Voraussetzungen oder Parameterwahl einschleusen. Bedingte Resultate,
  Modellidentitäten, numerische Illustrationen und physikalische Postulate getrennt ausweisen.
- Abweichungen, Gegenbeispiele und fehlgeschlagene Prüfungen dokumentieren, nicht wegfitten.
- Reproduktion aus versionierten Eingaben in einem frischen Prozess nachweisen. Koordinator,
  Subagent und externe Drittprüfung nicht gleichsetzen.
- Neue Kurationsdatensätze verwenden `review.schemaVersion: 2` und ein vollständig validiertes
  `integrityAudit`. Offene P0/P1-Befunde blockieren `verified` und Vollständigkeitsclaims.
- Reine Mathematik darf Predictive Validation als begründet nicht anwendbar einstufen; sie darf
  dadurch keine empirische Vorhersage behaupten.
- Keine Zugangsdaten lesen oder ausgeben, keine privaten lokalen Pfade veröffentlichen und keine
  unkontrollierten kostenpflichtigen Schleifen starten.
- Offene RH-, M1/T09- und SSZ-Probleme bleiben offen, bis ein tatsächlicher gültiger Nachweis
  vorliegt. Bestehende funktionierende URLs und kuratierte Inhalte bleiben erhalten.

Die ausführlichen Review- und Reproduktionsregeln stehen in
[`assets/docs/RH_PROOF_CANDIDATE_REVIEW_GUIDE.md`](assets/docs/RH_PROOF_CANDIDATE_REVIEW_GUIDE.md)
und [`README.md`](README.md).
