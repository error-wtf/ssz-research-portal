"""Generate the signed-sector lab from a pinned, clean beweise checkout (Markdown 3.11)."""
from pathlib import Path
import re, subprocess, sys, json
from html import escape as esc
from urllib.parse import quote
import markdown
import portal_shell as shell
root=Path(__file__).resolve().parents[1]
src=Path(sys.argv[1]).resolve()
sha='6c9ab1d5e8a7c7f94c1fcb560e32d7ce932b2fcc'
base='https://github.com/error-wtf/beweise/blob/'+sha+'/'
b='docs/rh-green-v11-b12/'
def git(*args):
    return subprocess.check_output(['git','-C',src,*args]).decode()
if git('rev-parse','HEAD').strip()!=sha or git('status','--porcelain'):
    raise ValueError('Expected clean pinned checkout '+sha)
def page(name,title,content):
    p='../' if '/' in name else ''
    (root/name).write_text(f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)} · SSZ</title><link rel="icon" href="{p}favicon.ico">
{shell.head_assets(p)}
<link rel="stylesheet" href="{p}assets/css/sektoren.css">
<script defer src="{p}assets/js/sektoren.js"></script></head><body>
{shell.navigation(p)}
<main id="main" class="page" data-no-generated-explanation data-portal-shell="{shell.SHELL_VERSION}">
<div class="sektor">{content}</div></main>{shell.footer(p)}</body></html>''')
notes=dict(line.split('|',1) for line in """step|Ein Primfaktor p fügt eine Kopie bei x/p mit Gewicht −1/p ein.
jump|Subtrahiere den alten Wert. Nur die skalierte Kopie bleibt übrig.
commute|Die gemischten Terme enthalten beide x/(pq). Die Reihenfolge der beiden Schritte ist gleichgültig.
eigen|Jede Skalierung multipliziert die Eigenfunktion mit w(p). Induktion über die Liste ergibt das Produkt.
split|Jeder Index gehört genau einer Seite des Schnitts an. Der Gleichheitsfall bleibt links.
cofactor_small|Wären beide Faktoren größer als y, wäre ihr Produkt größer als y².
telescope|Die Differenzen aufeinanderfolgender Restlisten addieren sich zum gesamten Sprung. Die leere Liste trägt null bei.
term|Eine Teilmenge Q liefert das Vorzeichen aus ihrer Länge und die Skalierung aus ihrem Produkt.
expansion|Trenne die Teillisten danach, ob sie den ersten Faktor enthalten. Der zweite Block ist das negative skalierte Bild des ersten.
gamma_majorant|In der positiven Halbachse ersetzt u=c√x die Wurzel. Die zusätzliche Potenz aus dx erzeugt (2j+1)!.
factorial_ratio|Zwei Anwendungen der Fakultätsrekursion geben den exakten Quotienten benachbarter Majoranten.
moment|Jede Ableitung nach z bringt in der Laplace-Darstellung ein Minuszeichen. Die Definition allein identifiziert das Integral noch nicht.
jet|Multipliziere die beiden Taylorpolynome. Der kubische Koeffizient enthält sowohl γ als auch die Fensterskala.
leading|Das Minus vor der Momentensumme kehrt beide Vorzeichen um. Die ersten zwei Momente verschwinden.
cauchy|Der Faktor (−1)ʲ hat Norm eins. Cauchys Abschätzung benötigt Holomorphie innen und die angegebene Randschranke.
disk_margin|Ziehe die Normen der beiden Störterme von eins ab. Das Ergebnis hält den regulierten Nenner von null fern.
poly|Der Index beginnt bei null. Bei n Summanden hat der letzte Nenner die Potenz n.
exact_remainder|Ziehe das endliche Polynom vom reziproken Abstand ab. Der Rest trägt den Faktor (t/L)ⁿ.
inside|Im Integrationsfenster gilt L−t ≥ L/2. Das begrenzt den Nenner des exakten Restes.
outside|Oberhalb L/3 ist L/t höchstens drei. Die Summe der rückwärts gezählten Potenzen liefert den Faktor 3(3ⁿ−1)/2.
coupled|Derselbe Vergleichsterm verschwindet aus der Summe exakt. Seine Wahl verändert die Gesamtschranke nicht.
signed_block|Der Kreuzterm bewahrt das relative Vorzeichen. Zwei einzelne Quadrate verlieren es.
deficit|Die obere Schranke für das Quadrat impliziert beide einseitigen Schranken. Benötigt wird nur die untere.
shell|Jeder verschobene Summand kostet höchstens C/Y. Die Anzahl kontrolliert die lokale Änderung, nicht den Ausgangswert.
sector_budget|Zerlege C+A in den Primzahlfehler und den Integrationsfehler. Beide Schranken stehen ausdrücklich in den Hypothesen.
coupled_lower|Die quadratische Annahme liefert die untere Schranke nach Aufhebung des gemeinsamen Terms. Diese Annahme bleibt für die arithmetischen Sektoren offen.""".splitlines())
notes.update(dict(line.split('|',1) for line in '''norm_trapRemTerm_le|Die Norm eines einzelnen Trapezfehlers wird mit der zweiten Ableitung und dem Maximum 1/8 des Kerns kontrolliert.
ratio_dichotomy_ge_two_pi|Ab der Schwelle 2π erzwingt der zusätzliche quadratische Exponent auch im Grenzfall das Verschwinden des Quotienten.
summable_telescope_rpow|Aufeinanderfolgende Potenzdifferenzen kürzen sich. Der letzte Randterm strebt gegen null.
thetaR_summable|Die exponentielle Dämpfung dominiert die Potenzgewichte der Theta-Reihe.
thetaR_term_nonneg|Auf dem positiven Halbstrahl entscheidet der Faktor 2πn² exp(2t)−3 über das Vorzeichen für n≥1.
trapKern_nonneg_le|Das Produkt der beiden Randabstände erreicht nach Halbierung in der Mitte den Wert 1/8.
trapRem|Die unendliche Summe addiert die Fehler aller Einheitsintervalle ab N.
P_fn_eq|Setze die zweite Ableitung des logarithmischen Terms in die Krümmung ein.
P_fn_ge|Die obere Schranke der zweiten logarithmischen Ableitung wird von der quadratischen Krümmung abgezogen.
P_fn_ge_19|Die Krümmung der Gauß-Komponente ist 20. Der logarithmische Beitrag kostet höchstens eins.
Phi_deriv_ge|Die lineare Steigung der quadratischen Komponente dominiert die logarithmische Korrektur.
Phi_strictConvexOn|Die positive zweite Ableitung begründet die strikte Konvexität des Potentials.
cParam_lt_one|Der Zähler liegt unter eins und der hyperbolische Kosinus ist mindestens eins.
cParam_pos|Zähler und Nenner sind für jeden reellen Parameter positiv.
cosh_eq_abs_bounds|Geradheit reduziert die Abschätzung auf die positive Halbachse und die Exponentialdarstellung.
cosh_two_bounds|Setze das doppelte Argument in die Exponentialschranken des hyperbolischen Kosinus ein.
denom_pos|Der positive Kosinusterm wird zu eins addiert. Der Nenner kann nicht verschwinden.
deriv_P_fn_eq|Werte die Ableitung der Krümmung mit dem dritten logarithmischen Term aus.
deriv_Phi_eq|Lies die Ableitungsfunktion aus dem lokalen Ableitungsnachweis ab.
hasDerivAt_P_fn|Differenziere die Krümmung und berücksichtige den inneren Faktor zwei.
hasDerivAt_Phi|Die Ableitung setzt sich aus 20t, der hyperbolischen Korrektur und dem negativen ersten logarithmischen Term zusammen.
hasDerivAt_deriv_Phi|Nochmaliges Ableiten liefert die Krümmung des Potentials.
profile_eq_exp_neg_Phi|Die positive Klammer lässt sich über den Logarithmus in den Exponenten ziehen.
profile_even|Quadrat und hyperbolischer Kosinus sind gerade. Der Vorzeichenwechsel lässt jeden Faktor gleich.
profile_pos|Der Exponentialfaktor und die Klammer sind getrennt strikt positiv.
profile_smooth|Produkte und Verkettungen der glatten Elementarfunktionen bleiben glatt.
F0_closed_differentiable|Exponentialfunktion und Kosinus sind ganz. Der Nenner ist konstant in der Frequenz.
fourierProfile_zero_differentiable|Die geschlossene Gaußformel überträgt die komplexe Differenzierbarkeit auf das Integral.
fourierProfile_zero_real_eq|Auf der reellen Achse stimmt die komplexe Formel mit ihrer reellen Darstellung überein.
fourierProfile_zero_root|Bei 20π+ib hebt der Kosinusquotient den Summanden eins auf.
hasDerivAt_F0_closed|Die Produktregel trennt den Gaußfaktor von der Ableitung des Kosinusterms.
margin_pos|Der Radius ist positiv und kleiner als b. Beide Faktoren der Randreserve sind daher positiv.
radius_lt_b|Die erste Schranke des Minimums ist b/2.
radius_pos|Im offenen Streifen sind alle drei Kandidaten für das Minimum positiv.
radius_strip|Die zwei halben Randabstände halten die gesamte Kreisscheibe im offenen Streifen.
boundary_flux_tendsto_zero|Die abfallende Majorante kontrolliert den Randfluss im Grenzübergang.
KB_integrable|Die Gaußdämpfung absorbiert das lineare exponentielle Wachstum der Majorante.
fourierProfile_differentiable|Der punktweise Ableitungsnachweis liefert Differenzierbarkeit für alle komplexen Frequenzen.
hasDerivAt_corrF|Die Produktregel liefert die Ableitung der kubischen Schur-Korrektur.
hasDerivAt_corrK_interior|Die Kettenregel liefert im Inneren den Faktor 1/β aus der skalierten Variablen.'''.splitlines()))
for i in range(4):
    notes['hasDerivAt_logTerm'+(str(i) if i else '')]=f'Die Ableitung der Ordnung {i+1} entsteht durch Differenzieren des Terms der Ordnung {i}. Der Nenner bleibt positiv.'
    notes['logTerm'+str(i+1)]=f'Expliziter Ausdruck der Ableitung der Ordnung {i+1} von log(1+c cosh t).'
lab='''<section><h2>Die Sektoren ausrechnen</h2><p>Das Fenster ist die Ableitung der vierfachen Faltung auf der logarithmischen Skala. Jeder Balken zeigt μ(n)W(n/X)/n. Türkis steht für kleine, Orange für große Primfaktoren. Die Nulllinie trennt die Vorzeichen.</p>
<label>Skala X<input id="scaleX" type="range" min="16" max="800" value="256"></label>
<svg id="terms" role="img" aria-label="Vorzeichen der einzelnen Möbius-Summanden" viewBox="0 0 640 195"></svg>
<output id="sums"></output><p>Endliche Gleitkommarechnung. Die vertikale Skala passt sich dem größten Beitrag an. Die Rechnung prüft keine asymptotische Schranke.</p></section>'''
notes.update(dict(profile='Das gerade Profil kombiniert eine Gaußglocke mit einer hyperbolischen Korrektur.',arithmetic_margin='Die Differenz zwischen 25/12 und der Fehlergrenze 1/12 beträgt zwei.',boundary_gap='Ein Fehler unter der Randreserve lässt den Abstand zu null positiv.',disk_zero='Das Maximumprinzip überträgt die Randkontrolle ins Innere der Kreisscheibe.',flux_balance='Gleiche Flüsse erlauben positive Summen. Der Vorzeichenwechsel liefert keinen Widerspruch.',nonreal_of_perturbation='Die Kreisscheibe bleibt im offenen Streifen. Ein darin gefundener Nullpunkt ist nicht reell.',schur='Die Schur-Reduktion bündelt die Terme einer quadratischen Form in einem Polynom.',schur_positive='Die untere Schranke am Randparameter überträgt sich auf das ganze Parameterintervall.',schur_quarter='Die Positivität bei u=1/4 wird auf Teilintervallen durch exakte Polynomrechnung geprüft.',simple_factor='Der entsprechende Faktor verschwindet einfach. Die Ableitung wird am Kandidaten ausgewertet.',slope_bound='Die unteren Schranken für Krümmung und Steigung kontrollieren den Quotienten.'))
jump='''<section><h2>Ein Primfaktor kommt hinzu</h2><p>Für B = 240 und X = 192 prüfen wir den Sprung im endlichen Modell W(v) = v². Die Skala rechts ist X/p und die Summengrenze ist ⌊B/p⌋. Durch Multiplikation mit X² wird jeder Beitrag ganzzahlig.</p>
<label>Neue Primzahl p<select id="prime"></select></label><svg viewBox="0 0 640 160" id="jumpbars" role="img" aria-label="Vorher, Sprung und nachher in Einheiten von X hoch minus zwei"></svg><output id="jumps"></output>
<p>Diese unabhängige Rechenprobe verwendet ein Polynom als Testfunktion. Für das Forschungsfenster darunter bleibt der Schnitt y = √(RX) fest vorgegeben.</p></section>'''
b13='docs/rh-green-v11-b13/'
matrix='''<section><span class="eyebrow">B13 · Gerichtete Vaughan-Summe</span><h2>Welche Paare bleiben übrig?</h2>
<p>Jede Zelle steht für ein Faktorenpaar (d,e). Beide Achsen laufen von 1 bis H, der Ursprung liegt links unten. Graue Streifen entfernen Faktoren bis D = ⌊X¹ᐟ³⌋. Violett markiert danach die Paare mit max(d,e)/ggT(d,e) ≤ Q.</p>
<div class="pair"><canvas width="666" height="666" style="width:100%;height:auto" id="matrix" role="img" aria-label="Rationale Strahlen und Vorzeichen im verbleibenden Quadrat"></canvas>
<div><label>Skala X<select id="b13x"><option>100</option><option>400</option><option selected>1024</option><option>10000</option></select></label>
<label>Maximale Richtungshöhe Q<input id="b13q" type="range" min="0" max="16" value="3"></label>
<pre id="b13stat" aria-live="polite"></pre>
<p>Türkis steht für positive und Orange für negative Beiträge. Hellgrau bedeutet null. B summiert die verbliebenen Zellen. T wird direkt mit der Möbius-Funktion berechnet.</p></div></div>
<p class="limit">Im Browser siehst du Gleitkommawerte. Die Abschätzung gilt für den entfernten Teil. Für den verbleibenden Teil fehlt die obere Schranke für Re B. Die kubische Kernschranke ist analytisch hergeleitet und steht in Lean als Voraussetzung.</p></section>'''
notes.update(dict(line.split('|',1) for line in '''entry|Möbius-Vorzeichen multiplizieren den harmonischen Fensterkern. Das äußere Minus erscheint erst in der Reduktion.
box|Das Rechteck enthält positive ganzzahlige Paare mit getrennten Obergrenzen.
box_card|Multipliziere die Anzahlen der zulässigen Zeilen und Spalten.
mu_bound|Die ganzzahlige Möbius-Funktion liegt betragsmäßig höchstens bei eins. Die komplexe Einbettung erhält den Betrag.
reduction|Die bekannte exakte Dirichlet-Faltung wird als Summe über das kartesische Produkt geschrieben.
entry_bound|Kürze die dritte Potenz von de/X mit dem Nenner de. Zwei Potenzen jedes Faktors bleiben stehen.
sparse_bound|Die Anzahl der ausgewählten Paare multipliziert die einheitliche Einzelabschätzung.
rectangle_bound|Höchstens AB Summanden im Rechteck liefern zusammen die dritte Potenz von AB/X.
box_mono|Eine größere Schranke in beiden Koordinaten erhält jedes vorher zulässige Paar.
core|Entferne zwei kurze Randstreifen und danach die ausgewählten Richtungen. Die Reihenfolge verhindert Doppelerfassung.
discard|Teleskopiere die Summen über die Restmengen. Schätze beide Randstreifen und die letzte Schnittmenge getrennt ab.
localization|Setze die gerichtete Doppelsumme in die exakte Reduktion ein. Durch das äußere Minus entsteht die Summe T+B.
bern|Das dritte Bernoulli-Polynom verschwindet an beiden Zellrändern sowie in der Mitte.
bern_bound|Der Betrag des Produkts der Randabstände ist höchstens 1/4. Der mittlere Faktor kostet höchstens 1/2.
variation_budget|Die drei Ableitungsterme kosten 18, 44 und 3. Der Nenner v⁴ ist mindestens eins.
quadrature_budget|Die Sprungmasse 16 und der glatte Beitrag 65/4 ergeben nach Division durch 48 einen Vorfaktor unter eins.
scale_budget|Die Ungleichungen D³≤X und H²≤RX führen beide Kosten auf den Nenner √X zurück.
localized_bound|Die Schranke für eine beliebige Menge mit höchstens kH Punkten benötigt keine Unabhängigkeit der Vorzeichen.
one_sided|Der Realteil liegt zwischen den beiden Normschranken. Das Minus vor B kehrt die gesuchte Richtung um.
rays|Für jeden Nenner v werden die Zähler bis v mit allen möglichen gemeinsamen Faktoren skaliert.
rays_card|Jeder Nenner erzeugt höchstens v⌊H/v⌋ Punkte, also höchstens H.
bothRays|Spiegle die Strahlen an der Diagonalen und bilde die Vereinigung.
both_card|Die Spiegelung kann die Zahl der Punkte höchstens verdoppeln.
ray_mem|Ein gemeinsamer ganzzahliger Faktor erzeugt einen Punkt des Strahls, solange seine größere Koordinate höchstens H ist.
slope_localization|Setze k=2Q in die Schranke für dünne Mengen ein. Die verbleibende Doppelsumme behält beide Möbius-Vorzeichen.'''.splitlines()))
records={}
b11='docs/rh-green-v11-b11/'
for tag,d,log in [('B13',b13,b13+'lean.txt'),('B11',b11,b11+'lean.txt'),('B12',b,b+'lean.txt'),('V5','docs/rh-green-v5/',b+'v5-types.txt'),('V4','docs/rh-green-v4/','docs/rh-green-v4/lean.txt')]:
    types=(src/log).read_text()
    deps=dict(re.findall(r'^DEPS (\S+) \[([^\]]*)\]',(src/d/'lean.txt').read_text(),re.M))
    for f in sorted((src/d).glob('*.lean')):
        if f.stem.startswith(('Check','Audit')): continue
        s=f.read_text()
        ns=re.search(r'^namespace (\S+)',s,re.M)[1]
        for m in re.finditer(r'^(?:noncomputable )?(def|theorem) (\S+)',s,re.M):
            k,name=m.groups()
            fullname=ns+'.'+name
            source=re.split(r'\n(?:/[-*]|end\b|open |namespace |section\b|(?:noncomputable )?(?:def|theorem) |#)',s[m.start():])[0].rstrip()
            t=re.search('^('+re.escape(fullname)+r"(?=\s).*?)\n'"+re.escape(fullname)+r"' depends on axioms: \[(.*?)\]",types,re.M|re.S)
            if not t: raise ValueError(fullname)
            doc=s[:m.start()].rstrip()
            note=doc.rsplit('/--',1)[-1][:-2].strip() if doc.endswith('-/') and '/--' in doc and '-/' not in doc.rsplit('/--',1)[-1][:-2] else ''
            if tag in ('B12','B13') or not note: note=notes.get(name, note)
            records[fullname]=(tag,name,k,source,t[1],t[2],note,base+d+f.name+'#L'+str(1+s[:m.start()].count('\n')),base+log,deps.get(fullname,'').split(','))
def slug(full):
    return 'proofs/sektor-'+full.replace("'",'-prime')+'.html'
links=[]
for full,(tag,name,k,code,typ,ax,note,url,log,ds) in records.items():
    dep=[d.strip() for d in ds if d.strip() in records]
    related=' · '.join(f'<a href="../{slug(d)}">{esc(d)}</a>' for d in dep) or 'Keine direkt referenzierte Deklaration aus diesem Teilregister.'
    evidence=''
    if tag!='V4' and k=='theorem':
        nano=(b13 if tag=='B13' else b11 if tag=='B11' else b)+('nanoda.txt' if tag in ('B12','B11','B13') else 'nanoda-v5-all.txt')
        evidence=f' · <a href="{base+nano}">Nanoda</a>'
    old='proofs/green-'+('v5-'+name if tag=='V5' else name.replace('_','-'))+'.html'
    earlier=f' <a href="../{old}">Bestehende Detailseite →</a>' if (root/old).exists() else ''
    page(slug(full),full,f'''<a href="../sektoren.html#register">← Register</a>{earlier}
<p class="eyebrow">{tag} · Lean 4 · {k}</p><h1>{esc(name)}</h1><p>{esc(note)}</p>
{matrix if tag=='B13' else jump+lab if tag=='B11' else lab if tag=='B12' else ''}<section><h2>Geprüfter Typ</h2><pre>{esc(typ)}</pre>
<p>{related}</p><p>Axiome · {esc(ax)}</p><a href="{url}">Quelle</a> · <a href="{log}">Typenprotokoll</a>{evidence}</section>
<section><h2>Quelltext schrittweise lesen</h2><p>Jeder Balken zeigt die Länge einer Zeile. Gold markiert die Auswahl. Der Player zeigt Quelltext, keine simulierten Lean-Ziele.</p>
<svg id="trace" role="img" aria-label="Zeilenlängen" viewBox="0 0 600 120"></svg>
<label><output id="step"></output><input id="line" type="range" min="1" value="1" aria-label="Zeile"></label>
<button class="button" id="prev">Zurück</button> <button class="button primary" id="next">Weiter</button>
<pre><span id="fragment"></span><span class="now" id="now"></span></pre>
<details><summary>Vollständige Deklaration</summary><pre id="src">{esc(code)}</pre></details></section>''')
    links.append(f'<a data-group="{tag}" href="{slug(full)}">{tag} · {esc(full)}</a>')
if len(records)!=235 or any('depends on axioms:' in x[4] or not x[6] for x in records.values()):
    raise ValueError('incomplete or merged declaration')
print('Declarations',len(records))
files=git('ls-files','-z','*.lean').strip('\0').split('\0')
for path in sorted(files,key=lambda s:(not s.startswith('docs/rh-green'),s)):
    links.append(f'<a data-group="Datei" href="{base+quote(path)}">{esc(path)}</a>')
report=markdown.markdown((src/b/'README.md').read_text().split('## 6 ·')[0].split('\n',1)[1]+'\n\n## 7 ·'+(src/b/'README.md').read_text().split('## 7 ·')[1])
report=report.replace('steht in Prüfbericht','steht im Prüfbericht').replace('href="../../','href="'+base).replace('href="../','href="'+base+'docs/').replace('## 7 ·','## 6 ·').replace('§6','Prüfbericht').replace('1–5 und 7','1–6').replace('>7 ·','>6 ·')
page('sektoren.html','Primfaktorsektoren und signierte Momente',f'''
<span class="eyebrow">Carmen Casu · Lino Casu · B11–B13</span>
<h1>Wo sich die Vorzeichen<br><span class="gradient-text">aufheben</span></h1>
<p>Die größten Primfaktoren teilen die Möbius-Summe in zwei Teile. Deren führende Beiträge haben denselben Betrag und entgegengesetzte Vorzeichen. Wie groß ist die Summe danach?</p>
<p class="limit"><strong>RH bleibt offen.</strong> 58 Lean-Theoreme und 14 Definitionen stützen einzelne Schritte. Der Vergleich mit einem Laplace-Integral ist analytisch hergeleitet. Die nötige Abschätzung für die Primzahlsumme fehlt.</p>
<a class="button primary" href="#register">Zum Register</a> <a class="button" href="{base+b}README.md">Herleitung</a>
{matrix}<p><a href="{base+b13}README.md">B13 · Herleitung und Prüfumfang</a> · <a href="{base+b13}lean.txt">19 Theoreme und sechs Definitionen</a> · <a href="{base+b13}nanoda.txt">Nanoda</a></p>{lab}{jump}<section><h2>Zwei Fakultäten im Vergleich</h2><div class="pair"><div>
<label>ℓ = log X<input id="ell" type="range" min="20" max="400" value="100" step="2"></label>
<label>Ordnung n<input id="order" type="range" min="0" max="50" value="25"></label>
<output id="stats"></output><p>Die Höhe zeigt log(Majorante)/ℓ. Die Linie bei −0,5 entspricht X⁻¹ᐟ². Werte oberhalb des Ausschnitts werden abgeschnitten.</p></div>
<div><svg id="curves" role="img" aria-label="Normierte absolute und signierte Majoranten" viewBox="0 0 690 280"></svg>
<p><strong style="color:#b66d10">Orange</strong> (2n+1)!/ℓⁿ⁺¹ · <strong style="color:#188686">Türkis</strong> n!/(0,8ⁿℓⁿ⁺¹)</p></div></div>
<p>Normierte Beispiele mit B=C₀=K=1. Die Kurven vergleichen Schranken für Koeffizienten. Sie messen keinen arithmetischen Rest.</p></section>
<article><details><summary>B11–B12 · Herleitung und Gegenprobe mit wachsenden Primzahlmengen</summary>{report}</details></article>
<section id="register"><h2>Beweise und Quellbestand</h2><p>{len(records)} Einzelansichten aus B11–B13, V5 und V4. Zusätzlich alle {len(files)} versionierten Lean-Dateien im Beweisrepo einschließlich Archiv, Fremdquellen und Prüfskripten. Dateitreffer sind keine geprüften Theoreme.</p>
<p><a href="{base+b}REVIEW.md">B12-Prüfbericht</a> · <a href="{base+b11}README.md">B11-Prüfbericht</a> · <a href="green-v5.html">Green-Labor</a> · <a href="provenance.html">Provenienz</a> · <a href="proof-atlas.html">Atlas</a></p>
<div class="pair"><label>Suche<input type="search" id="find" placeholder="z. B. expansion oder theta"></label><label>Bereich<select id="group"><option value="">Gesamter Bestand</option><option>B13</option><option>B11</option><option>B12</option><option>V5</option><option>V4</option><option>Datei</option></select></label></div>
<output id="count"></output><div class="slist" id="entries">{''.join(links)}</div></section>''')
