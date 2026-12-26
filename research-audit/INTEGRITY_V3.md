# Interner Prüfvermerk · Revision 3

Arbeitsbericht, kein Goldset-Eintrag. Der Status der arithmetischen RH-Verpflichtung bleibt OPEN. Die Einordnung gilt für den Profilnachweis und das Gegenmodell in RH_ABSCHLUSS.md. Beide beruhen auf den dort angegebenen Definitionen.

| Prinzip | Profil und Schur | Gegenmodell |
|---|---|---|
| P01 Zero Fitting | A=10 und L=1 wie in scaled_left_correction.py | Exakte parametrische Konstruktion ohne Messdaten |
| P02 Anti-Circularity | Quotient direkt aus Ableitungen, keine RH-Annahme | Nullstelle durch Fourier-Transformation, Positivität separat über Momente |
| P03 Independent Derivation | Eigenständige Rekursion in independent_profile.py und rationale Fernabschätzung | Explizite Wahl von c erzwingt die gewünschte Nullstelle als Gegenbeispiel, keine Vorhersage |
| P04 Fixed Input | Hashes der Prüfskripte in checkpoints/v3, Vergleich mit Revision 2 | Exakte Familie für 0<b<1/2, b=1/4 nur zur numerischen Kontrolle |
| P05 Predictive Validation | Keine empirische Hypothese | Keine empirische Hypothese |
| P06 No Post-hoc Adjustment | Stückweise Grenzen nach explorativem Test, als neue Abschätzung ausgewiesen, Parameter unverändert | Kein nachträgliches Angleichen von Residuen |
| P07 Independent Verification | Zweite Implementierung und frischer Prozess, gemeinsame Arb-Bibliothek, externe Prüfung fehlt | Formel und Quadratur mit reeller Kontrolle, externe Prüfung fehlt |
| P08 Falsification First | 500t und die pauschale Schranke M=40 bei x=1/3 scheitern in der angegebenen Verwendung | Die Nullsumme scheitert für jede Höhe der Familie, die echte Theta-Reihe bleibt davon unterschieden |

Die Gleichheit der frischen Zertifikate wurde byteweise geprüft. Die Programme verwenden Python assert und müssen ohne Optimierungsflag laufen. Der lokale Portaltest erfasst die Bedienung und Darstellung. Er ersetzt keine Prüfung einer veröffentlichten Version. Der Bericht ist keine Freigabe zur Veröffentlichung.
