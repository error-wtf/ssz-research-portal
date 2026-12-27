# SSZ.V26.Dual.dSum_sq

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für positive Zeiten und positives T₀ ist der Radikand positiv. Das Quadrat der reellen Wurzel liefert ihn unverändert zurück. Bei (4,1,5/8) ergibt sich (1/2)²=1/4. Für negatives T₀ würde die Lean-Wurzel null liefern, während 2T₀/S negativ wäre. Der Satz fordert ausdrücklich T₀>0.

Beispiel aus der Herleitung · Für T=1 beträgt das Quadrat 0,4. Eine Verdopplung von T verdoppelt dieses Quadrat, während der Faktor selbst nur um √2 wächst.

[Rechenkontrollen](../evidence/clock-selection/examples.json) und [Lean-Reproduktion](../evidence/clock-selection/reproduction.json) zu den [festen Eingaben](../evidence/clock-selection/inputs.json). SHA-256 der Quelle `cdf761f65a9088064d1fa4975b4ee54b51f935fbe39179f44d55de6fa90add3b`.

Bei negativem Radikanden gibt Real.sqrt in Lean null zurück. Die Gleichheit mit einem negativen Quotienten wäre dann falsch.
