"""Generate the four linked V32–35 reports from reviewed text and lab metadata."""
from pathlib import Path
import json
from portal_shell import navigation, footer, head_assets, head_meta

root = Path(__file__).resolve().parents[1]
src = 'https://github.com/error-wtf/beweise/blob/2da61bb7bfe4ce2f6cab3b60595762044cf8f294/docs/'
reports = {
32: ('Zwei Metriken im Schwachfeld',
'Gleiche Lichtablenkung erster Ordnung lässt verschiedene Periheldrehungen zu.',
'Für die areale Metrik mit Ξ = GM/(rc²) ist A = (1+Ξ)⁻². Der isotrope Radius ist ρ = r exp(−Ξ). In w = GM/(ρc²) lautet die Entwicklung A = 1 − 2w + 5w² + O(w³).',
'Unter minimaler Kopplung legen die M1-Materiegewichte eine positive Lapse D = exp(y) und den räumlichen Faktor D⁻² fest. Mit dem bedingten Fernfeld y = −w + O(w⁵) folgt A = 1 − 2w + 2w² + O(w³).',
'Vier Lean-Sätze prüfen die skalare Rekonstruktion, Polynomidentitäten und die beiden Perihelfaktoren. Die Wirkungsannahme und der Koordinatenwechsel sind analytische Schritte.',
'Bei γ = 1 ergibt β = 5/2 im arealen Modell die Hälfte der ART-Periheldrehung. β = 1 ergibt im statischen isotropen M1-Modell den vollen führenden Term. Eine dynamische Theorie ist damit nicht festgelegt.',
'Quadratische Beiträge zu A','5w²','2w²','w','0','0,05','0,0125','0','w = 0,02'),
33: ('Warum der Radius keine Kehle bildet',
'Ein globales Vakuumfeld mit endlicher quadratischer Energie kann die Schwelle q = 2/3 nicht erreichen.',
'Mit u = −log(ρ/ρ₀), q = ρy′ und b = ℓ exp(y)y′ lautet der Fluss dq/du = q[1+b²(3q−2)]/(1+6b²). Oberhalb der Schwelle wächst q bis mindestens 8/3. Dann ist dq/du ≥ q.',
'Die Energiedichte q² exp(−u) könnte danach nicht mehr gegen null fallen. Ihre Stammfunktion wäre unbeschränkt. Für R = ρ exp(−y) und den Eigenabstand s gilt deshalb dR/ds = 1−q > 1/3.',
'Der Satz barrier verwendet eine beschränkte Stammfunktion und die Flussgleichung. Die Zuordnung zum Vakuumfeld wird analytisch hergeleitet. Lean prüft auch die Einsetzung des zentralen Krümmungskoeffizienten.',
'Unter der zusätzlichen Annahme eines singulären Zweigs folgt R⁴ mal Kretschmann → 304/81. Weder die Existenz eines Minimierers noch T09 folgen aus dieser lokalen Geometrie.',
'Abstand zur Energieschranke','q','2/3','log b','−8','2','0,7','0','b = 1'),
34: ('Die instabile Lichtbahn',
'Der kritische Zweig erreicht q = 1/2 genau einmal. Dort besitzt das Lichtpotential ein Maximum.',
'Der Zähler von F = [1+b²(3q−2)]/(1+6b²) kann bei null nur abwärts kreuzen. Danach würde q nicht mehr wachsen. Das widerspricht dem inneren Grenzwert 2/3. Also gilt dq/du = qF > 0.',
'Das Lichtpotential C = D⁴/ρ² erfüllt ρC′/C = 4q−2. Am Ring gilt C″/C = −4(dq/du)/ρ² < 0. Die Instabilität der Nullbahn legt noch keine beobachtete Helligkeitsverteilung fest.',
'Lean prüft das Vorzeichen von F, strenge Monotonie und die eindeutige Schwellenüberschreitung unter den Zweigannahmen. Die Lichtgeodäte wird im statischen isotropen M1-Modell ausgewertet.',
'Das Originalshooting liefert L⋆ ≈ 2,712474. Die Rückwärtsrechnung ergibt Rₚₕ/μ ≈ 2,367885 und den kritischen Stoßparameter Rₚₕ/(μDₚₕ) ≈ 4,876965. Die Schwarzschild-Werte sind 3 und 3√3. Eine erreichte Maximalmasse ist damit nicht bewiesen.',
'Lichtbahn auf dem kritischen Profil','q','1/2','log b','−8','2','0,7','0','Zum Ring'),
35: ('Genau eine marginal stabile Kreisbahn',
'Ein positiver integrierender Faktor schließt einen zweiten Schnitt und eine tangentiale Berührung aus.',
'Vor dem Photonenring ist q < 1/2. Für zeitartige Kreisbahnen entscheidet S = 2(1−q)(1−2q)−F über die radiale Stabilität. Außen ist S positiv, am Ring negativ.',
'Die Ableitung hat die Form Ṡ = A(q)P(q)+B(u)S. Mit A > 0 und Y = S exp(−∫B) hat Y′ das Vorzeichen von P. Das Polynom wechselt bei q ≈ 0,281698 einmal von negativ zu positiv. Y fällt bis zum Minimum und steigt dann bis zum noch negativen Ringwert. Nur der fallende Abschnitt kann null erreichen.',
'Der Lean-Satz unique_on_branch verwendet die beiden Flussgleichungen, F > 0, einen äußeren stabilen Punkt, beliebig kleine positive q und einen Ringzeitpunkt. Die analytische Zuordnung zum effektiven Potential setzt die M1-Kopplung voraus.',
'Numerisch ergeben sich q_ISCO ≈ 0,205125 und R_ISCO/μ ≈ 5,895111 gegenüber 6 bei Schwarzschild. Am Photonenring gilt Λ/Ω = √F ≈ 0,530687. Dieser Quotient misst die Instabilität der Lichtbahn in Koordinatenzeit.',
'Vorzeichen der Stabilitätsfunktion','S','Nullniveau','log b','−8','2','1','−0,4','Zur ISCO')
}
links = ' · '.join(f'<a href="ssz-v{n}.html">V{n}</a>' for n in reports)
for n, data in reports.items():
    title, lead, first, second, formal, numbers, label, curve, ref, axis, low, high, top, bottom, focus = data
    path = src+f'ssz-v{n}/'
    labs=[]
    prefix = 'field-' if n<34 else 'orbit-'
    for f in sorted((root/'proofs').glob(prefix+'*.html')):
        rec=json.loads((root/'data/proof-atlas/curation'/(f.stem[6:]+'.json')).read_text())
        if rec['fullName'].startswith(f'SSZ.V{n}.'):
            labs.append(f'<a href="proofs/{f.name}">{rec["fullName"].split(".")[-1]}</a>')
    more = ' · '.join(labs)
    if n==34:
        more+=' · '+f'<a href="{path}v32_kehle.py">Originalskript</a> · <a href="{path}shooting.txt">Radau-Ausgabe</a>'
    if n==35:
        more+=' · '+f'<a href="{path}DERIVATION.md">Zweite Herleitung</a> · <a href="{path}orbits.py">Rechenweg</a> · <a href="{path}orbits.txt">Drei Integrationsläufe</a>'
    model = ('Quadratische Terme der beiden Reihen in derselben Koordinate. Der große Bereich dient der Sichtbarkeit.' if n==32 else
        'Rechenbeispiel mit μ = GM/c² und ℓ/μ ≈ 2,7124744254. Die Integration beginnt bei log b = 8 und läuft nach außen mit RK4 und Schritt 0,002. Die Bahnschwellen werden im Gitterintervall durch Bisektion verfeinert. Die Zahlen sind keine Intervallzertifikate.')
    html=f'''<!doctype html>
<html lang="de"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>SSZ V{n} · {title}</title>{head_meta('',lead)}{head_assets('')}
<script defer src="assets/js/critical-orbits.js"></script></head><body>{navigation('')}
<main class="page" id="main"><header class="section"><p class="eyebrow">SSZ · V{n} · Carmen Casu und Lino Casu</p>
<h1>{title}</h1><p class="lead">{lead}</p><nav aria-label="Forschungsreihe"><a href="ssz-v31.html">V31</a> · {links} · <a href="weak-field.html#v32">Weak field</a></nav></header>
<section class="section grid grid-2"><article class="card"><h2>Ausgangspunkt</h2><p>{first}</p><p>{second}</p></article>
<article class="card"><h2>Was Lean prüft</h2><p>{formal}</p><p><a href="{path}kernel.jsonl">Kerneltypen und Axiome</a> · <a href="{path}README.md">Herleitung</a></p></article></section>
<section class="section card" id="profile" data-version="{n}"><h2>{label}</h2><p>Türkis zeigt {curve}. Die gestrichelte Linie markiert {ref}.</p>
<svg width="100%" viewBox="0 0 640 258" role="img" aria-label="{label} über {axis}">
<path d="M52 30V218H600" fill="none" stroke="currentColor"/><g font-size="16" fill="currentColor"><text x="46" y="34" text-anchor="end">{top}</text><text x="46" y="218" text-anchor="end">{bottom}</text><text x="52" y="245">{low}</text><text x="303" y="245">{axis}</text><text x="600" y="245" text-anchor="end">{high}</text></g>
<polyline id="line-a" fill="none" stroke="#0aaba4" stroke-width="3"/><polyline id="line-b" fill="none" stroke="#d88a21" stroke-dasharray="7 4" stroke-width="2"/>
<line y1="30" y2="218" id="cursor" stroke="currentColor" opacity=".55"/><circle id="marker" r="6" fill="#d88a21"/></svg>
<label for="position">{axis}</label> <input type="range" id="position" min="0" step="1"> <button class="nav-button" id="focus-point">{focus}</button>
<p><output for="position" id="values"></output></p><p id="interpretation"></p><small>{model}</small></section>
<section class="section"><h2>Einordnung</h2><p>{numbers}</p><h2>Einzelprüfungen und Belege</h2><p class="notice">{more}</p><a href="proof-atlas.html">Zum Proof Atlas</a></section></main>{footer('')}</body></html>
'''
    (root/f'ssz-v{n}.html').write_text(html)
