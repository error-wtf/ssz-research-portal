# GreenV6.ExactTailNoGo.exact_theta_tail_nogo_theorem

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Haupttheorem von Revision 6: Selbst exakte Übereinstimmung mit der vollständigen Riemann-Theta-Reihe außerhalb [−2R, 2R] schließt bei glatten (C^∞) Profilen eine einfache nichtreelle Fourier-Nullstelle nicht aus.

- **Quelle:** `docs/rh-green-v6/ExactThetaTailNoGo.lean` Zeile 84 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `111bff8faab6d2f56e969e5e6aa974a0026cd43bfe821fc6cc5c7847f7e03b7e`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Trennt C^∞ (θ̃_R) strikt von C^ω (real_analytic_tail_rigidity). Für realAnalyticAsympVar wird keine nichtreelle Nullstelle behauptet.
