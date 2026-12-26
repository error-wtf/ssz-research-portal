# Lokale QA `a4-2fa23dbcce` (eigen/ssz)

Quellen-HEAD: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`
Queue-Pin: `b5b44c41028742449ac9ce5bdf80b3219718f2b6`

## Ergebnis

- Eigene Schwester-QA: **32/32 Checks bestanden**.
- Wiederverwendete mathematische QA der unveränderten geteilten Seite:
  **179/179 Checks bestanden** (`shared/report.json`).
- Frisch assertiert: eigen/ssz- und projekte-Quelldatei jeweils 6.714 Bytes,
  byte-identisch, SHA-256
  `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`;
  `TotDeriv.a4` in beiden auf Zeile 100.
- Geteilte Seite unverändert bei SHA-256
  `5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87`.
- Browser: Schwester-Item und eigen/ssz-Quelllink sichtbar, fünf Player-Schritte,
  Parameterlauf `a4(3,5)=7.5`, Vorwärtsnavigation und mobile Darstellung ohne
  Dokument-Overflow.
- Schema 2: eigener Review und achtzeiliges Goldset; Integritätsgate bestanden.
  Sieben PASS und Predictive Validation begründet nicht anwendbar.
- P2 präzisiert: `#print` zeigt sorryAx für drei genannte Derivationstheoreme;
  vier weitere Helper-Beweise schlugen ebenfalls fehl. Keine dateiweite
  Exakt-drei-Behauptung.
- Historical Receipt und Reproduktion bleiben der projekte-Einheit zugeordnet;
  Übertragung nur über Byte-Identität, `freshEigenLeanRun=false`.

## Queue-Sperre vor Veröffentlichung

Der echte Ingest ergibt für die Schwester **13/14**: alle Felder außer
`publicly_reachable` sind erfüllt, `nextActions=['deploy_and_http_verify']`.
Gesamtwerte: 6.909 Deklarationen, 30 Kurationsdatensätze,
`derivation_verified=30`, aber weiterhin `fullyComplete14of14=29` und
`publicly_reachable=29`.

`publicEvidence` ist in diesem lokalen Stand `null`. Die öffentliche
Veröffentlichung und 14/14 werden erst nach tatsächlichem HTTP-/Hash-Nachweis
registriert. Keine offene RH-, M1/T09- oder SSZ-Verpflichtung wird durch diese
Definition als gelöst ausgegeben.

## Reproduktion

```bash
python3 scripts/build_a4_eigen_ssz_record.py
python3 scripts/qa_totderiv_a4_eigen_ssz_page.py BASE_URL OUTPUT_DIRECTORY
```

Die QA führt zunächst die vollständige Shared-Page-Suite aus und ergänzt die
schwester-spezifischen statischen, Queue-, Browser- und öffentlichen
Record-Checks. `content-hashes.json` bindet Berichte, Screenshots, Datensatz,
Review, Goldset, Skripte und Queue-Artefakte.
