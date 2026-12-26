# Unabhängiges Pre-Commit-Review R1 und Fix-Nachweis

**Datum:** 2026-12-21
**Reviewer:** `portal-precommit-r1`, unabhängiger Read-only-Subagent
**Fix-Durchgang:** `portal-fix-r1`, separater Subagent
**Koordinator-Nachprüfung:** anschließend erneut ausgeführt

## Ausgangsbefund

Das erste Review urteilte **fail-closed**. Es meldete vier Blocker:

1. Upstream-Daten wurden in `proof-atlas.js` teilweise unescaped in `innerHTML` eingesetzt; Quellen- und iframe-URLs waren nicht auf sichere Schemata/Pfade beschränkt.
2. Fünf hart codierte Player-Schrittlisten wurden als kuratiert beziehungsweise `KERNEL_AUDITED` dargestellt, obwohl ihnen keine entsprechenden versionierten Kurations-/Review-Datensätze zugrunde lagen; ein RH-Slot bezeichnete außerdem ein anderes Theorem als der reviewte Datensatz.
3. Leere Quellhashes konnten durch `"" == ""` fälschlich als aktuell gelten.
4. Statische Atlas-Metadaten wichen von der tatsächlichen Manifestrevision ab.

Weitere konkrete Befunde betrafen Listen-Payloads, Deep-Link-Formate, nichtatomare Worker-Claims, modulweit geerbte Kernel-Receipts, ISO-Zeitnachweise, Pfad-Traversal beim Lean-Lesen und hart codierte Audit-Zahlen.

## Ausgeführte Korrekturen

- Zentrale escaping-, URL-, Pfad-, Anker- und Deep-Link-Helfer in `assets/js/proof-atlas-utils.js`; Upstream-Texte werden escaped oder per `textContent` eingefügt. Unsichere externe URLs und Kurationspfade werden entfernt.
- Der Atlas-Player lädt ausschließlich versionierte Kurationsdatensätze mit aktueller Hash-Bindung. Die hart codierten Schrittlisten wurden entfernt.
- Deklarationen behalten ihre vollständige SHA-256; Kurationsdatensätze müssen bei vorhandener Full-Hash-Angabe exakt übereinstimmen. Leere oder malformed Hashes schlagen fehl. `publicEvidence` verlangt zusätzlich einen validen ISO-8601-Zeitpunkt und einen wohlgeformten Content-Hash.
- Sämtliche sichtbaren Atlas-Zahlen und Domain-Beschriftungen werden aus dem Manifest gerendert; statische Zahlen-Fallbacks wurden durch neutrale Ladehinweise ersetzt.
- Worker-State-Schreibzugriffe sind atomar; Claims verwendet ein Interprozess-Lock. Lean-Quellpfade werden vor dem Lesen auf Traversal und Symlink-Ausbrüche geprüft.
- `kernel_receipt` akzeptiert nur noch einen passenden Kernel-Export oder deklarationsbezogenes Compile-Log, nicht mehr allein den modulweit geerbten Status `STRENG_NANODA`. Die ehrliche Zahl sank deshalb von 5.237 auf **1.866**.
- Listen-/Dict-Payloads, kanonische und Legacy-Deep-Links sowie die zuvor hart codierten Audit-Zahlen wurden korrigiert beziehungsweise aus den tatsächlichen Quellen abgeleitet.

## Unabhängige und koordinierende Gegenproben

- **47/47 Python-Tests** bestanden.
- Security-Helper-, JavaScript-Syntax-, Guide-, Erklärungs-, Synthese-, Physik-, JIF- und Qubit-Tests bestanden.
- Content-, Link-, Secret-, Claims-, JSON-Schema- und Provenance-Validatoren bestanden.
- **26/26 Playwright-Funktionschecks**, keine Konsolen-/Seitenfehler, keine horizontale Überbreite bei 390 px.
- Eigener Route-Poisoning-Test mit `<img onerror>`- und `javascript:`-Payloads in Manifest-, Obligations- und sämtlichen Domain-Antworten: **0 Ausführungen, 0 injizierte Elemente**, gefährliche href-Werte entfernt. Maschinenlesbarer Nachweis: `data/proof-atlas/qa/security-xss-probe.json`.

## Separat bestätigte Alt- und Umweltbefunde

Die folgenden Fehler wurden in einem sauberen Worktree exakt auf Baseline `dc5c842` reproduziert und sind keine Regression dieses Change Sets:

- `test_spec_guardrails.js`: fehlende statische Reading-Compass-Markup auf Bestandsseiten.
- `test_rh_visuals.js`: abweichender gepinnter Manuskript-Hash in einer von diesem Change Set unangetasteten Datei.
- `test_browser_scientific_ui.js`: fehlender Binary `chromium-browser` in der Umgebung; der versionierte QA-Lauf verwendet stattdessen nachweislich das installierte Chromium über Playwright.

Diese Altbefunde werden nicht durch Abschwächen der Tests verdeckt und bleiben als separate technische Schulden sichtbar.

## Wissenschaftliche Grenze

Die Korrekturen betreffen Portal-Sicherheit, Evidenzbindung und ehrliche Statusanzeige. Sie schließen weder den unbedingten RH-Producer noch Poisson–Fourier, M1/T09 oder offene SSZ-Physikverpflichtungen. Die RH-Einzelseite bleibt ausdrücklich eine bedingte Implikation.
