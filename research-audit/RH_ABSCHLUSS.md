# Wo der Green-Beweis endet

**Mathematischer Prüfbericht · Revision 3 · 26. Dezember 2026**

## Ergebnis

Für die untersuchte Theta-Reihe lässt sich die Positivität beider lokalen Matrizen einschließlich Fernbereich mit der ursprünglichen Korrektur A=10, L=1 begründen. Der Übergang zur behaupteten globalen Nullsumme scheitert. Ein explizites Gegenmodell zeigt darüber hinaus, dass die verwendeten Positivitäts- und Randbedingungen allein keine reellen Fourier-Nullstellen erzwingen. Es hat für jede vorgegebene Höhe b zwischen 0 und 1/2 eine Nullstelle bei 20π+ib.

Das Gegenmodell ist eine andere Funktion. Es widerlegt eine allgemeine Schlussregel. Die Riemannsche Vermutung bleibt offen.

## 1. Definitionen

Betrachtet wird die Version 2ec72af der Riemann-Zeta-Zero-Finding-Suite, insbesondere RH_PROOF_CANDIDATE_COMPLETE.md, Abschnitte 2 bis 5. Für t≥0 setze z=π exp(2t) und

    θ(t) = π exp(5t/2) Σ n² (2n²z−3) exp(−n²z),  n=1,2,…
    Φ = −log θ,   P = Φ″,   T = 2Φ′−Φ‴/P,   q = exp(2Φ−2βt).

Die Reihe ist positiv für t≥0. Die Gauß-Poisson-Identität macht W(t)=exp(t/2) Σ exp(−n²z), nun über alle ganzen n, gerade. Gliedweises Differenzieren ergibt θ=(W″−W/4)/4. Auf jedem kompakten Intervall rechtfertigt eine Gauß-Majorante mit polynomialem Faktor die Ableitungen. Also ist θ gerade und T(0)=0, sobald P(0)>0.

Für 0<β≤1/2 und x=t/β sei f(x)=10x(1−x)² auf [0,1] und sonst null für x>1. Setze k=β²f. Die beiden benötigten Skalarbedingungen für t>0 sind T>0 und

    G = (1+k)(T−4β) + k′ − P k²/(2β) > 0.

Sie folgen aus dem Schur-Komplement der linken Matrix und der Diagonalform rechts. Voraussetzung ist P>0. Die beiden Implementierungen des Namens T unterscheiden sich um den Faktor P. Alle folgenden Abschätzungen gelten dem Quotienten.

## 2. Kompaktintervall mit zweiter Implementierung

Für v=n²z hat das j-te Ableitungsglied die Form π n² exp(5t/2−v) Qⱼ(v). Aus der Produktregel folgt

    Q₀(v)=2v−3,    Qⱼ₊₁=(5/2−2v)Qⱼ+2vQⱼ′.

Auf [0,1/2] ist 3n²≤v≤10n². Für j≤4 und Qⱼ=Σ aᵢvⁱ ist der Betrag jedes Glieds höchstens 20(Σ |aᵢ|10ⁱ)n¹² exp(−3n²). Ab n=6 ist der Quotient aufeinanderfolgender Majoranten höchstens (7/6)¹² exp(−39)<1/2. Zweimal das erste ausgelassene Majorantenglied genügt daher als symmetrischer Fehlerradius.

Das Programm independent_profile.py verwendet fünf Summanden und 192-Bit-Arb-Arithmetik ohne Imports aus der Suite. Auf 1108 lückenlos anschließenden dyadischen Intervallen prüft es P>0. Für t≤1/256 prüft es T′−27>0, darüber T−27t>0. Mit T(0)=0 folgt T≥27t. Zusätzlich gelten die folgenden Obergrenzen für P.

| t | obere Grenze |
|---|---:|
| 0 bis 3/16 | 22 |
| 3/16 bis 1/4 | 27 |
| 1/4 bis 1/2 | 40 |

Die erste Implementierung nutzte 30 Summanden, 256 Bit und die Restgliedroutine der Suite. Beide verwenden Arb. Das ist eine Kontrolle mit verschiedenem Rechenweg, keine externe formale Verifikation.

Für t≤β und u=β² folgt bei P≤M

    G/β ≥ (1+u f)(27x−4)+f′−u M f²/2.

Da t≤x/2, genügen auf den x-Intervallen [0,3/8], [3/8,1/2] und [1/2,1] die Werte M=22,27,40. Wegen der affinen Abhängigkeit von u genügen jeweils 0 und 1/4. Alle sechs Polynome sind am linken Rand positiv und haben nach exakter Sturm-Zählung keine Nullstelle im Teilintervall. Die zweite Kontrolle verwendet positive Bernstein-Koeffizienten nach Unterteilung. Für β<t≤1/2 gilt direkt G=T−4β>0.

## 3. Fernbereich ohne Verwechslung von Zähler und Quotient

Für t≥1/2 gilt z>8. Schreibe θ=θ₁(1+R), wobei θ₁ der erste Summand ist. Für n≥2 und w=(n²−1)z gilt

    R = Σ hₙ exp(−w),   hₙ = n⁴ + n²(n²−1) 3/(2z−3).

Mit D=2z d/dz gelten für j=0,…,3 die groben Schranken |Dʲhₙ|≤20n⁴ und |Dʲ exp(−w)|≤10 wʲ exp(−w). Für die erste Aussage prüft global_check.py die Zähler und Nenner von 19±Dʲ(3/(2z−3)) nach z=8+y auf positive konstante und nichtnegative übrige Koeffizienten. Für die zweite erzeugt die Rekursion b₀=1, bⱼ₊₁=2w(bⱼ′−bⱼ) die Faktoren vor exp(−w). Es genügt w≥24.

Die Leibnizregel liefert höchstens 1600 n⁴ w³ exp(−w) pro Summand für jede dieser Ableitungen. Da w³ exp(−w) für w≥24 fällt, ist w durch 8(n²−1) ersetzbar. Der Quotient der verbleibenden Majoranten n¹⁰ exp(−8(n²−1)) ist höchstens (3/2)¹⁰ exp(−40). Damit gilt gleichmäßig

    |DʲR| ≤ 1600·8³·2¹⁰ exp(−24) / (1−(3/2)¹⁰ exp(−40)) < 1/20.

Das Skript verwendet nur die schwächere rationale Schranke e>27/10. Wegen R≥0 sind die ersten drei Ableitungen von log(1+R) betragsmäßig kleiner als 1/10. Für die dritte genügt B+3B²+2B³ mit B=1/20.

Für p=(−log θ₁)′=2z−5/2−4z/(2z−3) ergibt dieselbe Polynomprüfung p>z, Dp>4z und D²p<8z. Somit

    Φ′>z−1/10,   P>4z−1/10,   Φ‴<8z+1/10,
    T>2(z−1/10)−(8z+1/10)/(4z−1/10)>12.

Die letzte Ungleichung folgt bereits aus z≥8 und einem Quotienten kleiner als 3. Im Fernbereich ist k=k′=0, also G=T−4β>10. Damit sind die lokalen Bedingungen auf dem gesamten offenen Halbstrahl abgedeckt.

## 4. Randwerte und Orientierung

Für α=a+iβ definiere u₊(x)=−exp(−iαx)∫ₓ^∞ exp(iαy)θ(y)dy und u₋ analog mit positivem Vorzeichen von −∞ bis x. Setze F=−i(u′+Φ′u), Y=(u,F) und Z(t)=diag(1,−1)Y₋(−t). Beide Zustände lösen u′+iαu=θ. Ihre Differenz ist exp(−iαx) mal der Fourier-Transformierten.

Konvexität gibt am rechten bzw. reflektierten linken Ende |u|≤θ/(Φ′±β). Für R≥1/2 kann man m=7 und P≥31 wählen. Aus |F|≤θ+(Φ′+|α|)|u| folgt für beide Flüsse bei R≥1/2

    |M| ≤ exp(−2βR) [(m−β)⁻² + (1+m/(m−β)+|α|/(m−β))²/31].

Beide Randwerte verschwinden. Hier ist M₊=q(−|u|²+|F|²/P) und m₋(t)=M₋(−t)=q(−|Z₁|²+(1+k)|Z₂|²/P). Differentiation liefert rechts und im reflektierten Parameter positive Energiedichten. Für die linke Seite gilt exakt

    E₋(R) = ∫₀ᴿ m₋′(t) dt = M₋(−R)−M₋(0).

Also E₋=−M₋(0) und E₊=−M₊(0). Bei einer Fourier-Nullstelle stimmen u und F am Ursprung überein. Da k(0)=0, erhält man E₋=E₊. Die Summe ist bei nichttrivialen Zuständen positiv. Ein Vorzeichenwechsel der linken Form ändert zugleich ihre Ableitung.

## 5. Exaktes Gegenmodell für jede Höhe im Streifen

Wähle beliebig 0<b<1/2 und setze

    c = exp(−1/40)/cosh(b/20),
    θ_b(t) = exp(−10t²)(1+c cosh t).

Dieses Profil ist gerade, positiv und glatt. Die Gauß-Transformation, auch für komplexe Argumente durch absolute Konvergenz und analytische Fortsetzung gültig, ergibt

    F_b(α) = √(π/10) exp(−α²/40) [1+cos(α/20)/cosh(b/20)].

Bei α=20π+ib ist die Klammer exakt null. Für reelles α bleibt sie strikt positiv. Die Fourier-Nullstelle ist einfach, weil sin(π+ib/20) ungleich null ist.

### Prüfung aller für die Bilanz nötigen Eigenschaften

Schreibe L=log(1+c cosh t). Die Gewichte c exp(−t)/2, 1, c exp(t)/2 auf −1,0,1 ergeben nach Normierung eine Zufallsvariable X. Ableiten des Logarithmus der Gewichtssumme gibt L″=Var(X) sowie L⁽⁴⁾=E[(X−EX)⁴]−3Var(X)². Wegen |X−EX|≤2 ist das vierte Zentralmoment höchstens 4Var(X). Folglich 0≤L″≤1 und |L⁽⁴⁾|≤4. Aus Geradheit folgt L‴(0)=0.

Damit gelten für Φ_b=10t²−L und t≥0

    19≤P≤20,   Φ_b′≥19t,   |Φ_b‴|≤4t,
    T≥(38−4/19)t>27t  für t>0.

Die obige Schur-Abschätzung mit M=20 gilt sogar auf dem ganzen x-Intervall. Die zwei Randpolynome sind wiederum strikt positiv. Jenseits des Trägers gilt T−4β>0. Die Randwertabschätzung verwendet hier m=7 und P≥19. Alle Vorzeichen, das Matching und das Verschwinden der äußeren Flüsse sind also gleichzeitig mit der nichtreellen Nullstelle erfüllt.

**Reichweite.** Jede Argumentation, die nur Geradheit, Positivität, diese lokalen Matrixungleichungen, die Volterra-Gleichungen, Matching und verschwindende Randflüsse verwendet, kann die gewünschte Nullstellenfreiheit nicht herleiten. Das Gegenmodell besitzt weder die konkrete arithmetische Theta-Reihe noch deren spezielle doppelt exponentielle Asymptotik. Ein neuer Ansatz muss zusätzliche Eigenschaften nutzen. Der Befund schließt andere RH-Beweise nicht aus.

## 6. Reproduktion und Negativkontrollen

Die Zertifikate liegen unter certificates, die Programme unter scripts. Aus dem Verzeichnis research-audit mit Python 3.14, python-flint 0.9.0, SymPy 1.14 und mpmath 1.4.1 ausführen.

    python scripts/independent_profile.py
    python scripts/verify_compact.py
    python scripts/global_check.py

Die Bernstein-Prüfung liest das gespeicherte kompakte Zertifikat der Vorrevision. Die neue Profilrechnung benötigt keine externe Repository-Kopie. Für b=1/4 liegt das numerische Fourier-Residuum bei 85 Dezimalstellen unter 10⁻⁸⁹. Die Kontrolle bei 20π liegt bei etwa 6·10⁻⁴⁸. Entscheidend für die Nullstelle ist die exakte Formel. Die Quadratur ist eine zusätzliche Kontrolle. Keine Lean-Verifikation und keine unabhängige externe Begutachtung.
