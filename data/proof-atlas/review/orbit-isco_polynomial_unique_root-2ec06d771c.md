# SSZ.V35.isco_polynomial_unique_root

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Die abgeleitete Hilfsfunktion hat für x>0 die Steigung 4x³+15x²+48x+40+84/x². Diese ist positiv. Die Umkehrung x=2q/(1−2q) ordnet jedem q im Intervall ein positives x zu. Die Nullstelle von P kennzeichnet eine mögliche Richtungsänderung. Die tatsächliche ISCO erfüllt S=0.

Beispiel aus der Herleitung · Die Nullstelle liegt näherungsweise bei 0,28169794. Der Regler startet bei 0,2817, einem gerundeten Wert. Links und rechts davon wechseln beide Kurven in derselben Richtung das Vorzeichen.

[Rechenkontrollen](../evidence/orbit/examples.json) und [Lean-Reproduktion](../evidence/orbit/reproduction.json) zu den [festen Eingaben](../evidence/orbit/inputs.json). SHA-256 der Quelle `689e0c826a11ffde80922aaf8022c79a1b3b34705fac151a078acd47563a2f24`.

Die Aussage betrifft die eindeutige Nullstelle von P im ganzen offenen Intervall. Der Plot zeigt einen Ausschnitt. Die Zahl der Schnittpunkte einer konkreten Vakuumlösung mit der Stabilitätsgrenze erfordert weitere Argumente.
