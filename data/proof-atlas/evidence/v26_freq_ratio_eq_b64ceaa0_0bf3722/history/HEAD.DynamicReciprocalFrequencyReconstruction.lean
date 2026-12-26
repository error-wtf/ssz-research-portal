import DiscreteSagnacTicks

/-!
# DynamicReciprocalFrequencyReconstruction — frequenzbasierte Euler–Sagnac-Rekonstruktion (algebraischer Kern)

Erweiterung der Euler–Sagnac-Rekonstruktion des Dossiers V26_SagnacClosure um die
Frequenzperspektive: statt aus den Tick-Anzahlen n₊, n₋ (Modul `DiscreteSagnacTicks`,
Namespace `SSZ.V27`) werden Geschwindigkeitsparameter β, Lorentzfaktor γ und
Einheitskreisfaktor D aus einem reziproken Doppler-Paar f₊, f₋ mit Referenzfrequenz f₀
rekonstruiert; zusätzlich werden die diskreten Eigenzeit- und Phasengrößen τ̃ und J̃ aus
n₊, n₋, f₀ hergeleitet und mit γ verknüpft.

EHRLICHKEIT / Scope (verbindlich):
- Die reziproke Doppler-Beziehung f₊ · f₋ = f₀² ist eine HYPOTHESE der Struktur
  `RecipDoppler` (analog zum Leibniz-Axiom der Struktur `TotDeriv`), KEINE aus der
  Physik abgeleitete Aussage. Aus diesem Modul folgt keine unabhängige physikalische
  Uhrenselektion.
- Die Messanordnung (Synchronisation, Signalrichtung, Signallaufzeit) und die Frage,
  ob gemessene Doppler-Frequenzen mit gezählten Traversal-Zeiten gleichgesetzt werden
  dürfen, bleiben außerhalb dieses Moduls.
- Nicht enthalten (spätere Einheiten): Beschleunigungsrekonstruktion aus
  Frequenzänderungen (HasDerivAt), das Eigenzeitintegral und die Konvergenz der
  diskreten Approximation.

Alle Sätze sind ohne `sorry` und ausschließlich auf den Standardaxiomen
[propext, Classical.choice, Quot.sound] bewiesen.
-/

set_option autoImplicit false

namespace SSZ.V26.Freq

/-- Reziprokes Doppler-Paar: zwei positive Frequenzen f₊, f₋ um eine positive
Referenzfrequenz f₀ mit der Produktidentität f₊ · f₋ = f₀² (ANNAHME, s. Modulkopf). -/
structure RecipDoppler where
  fPlus : ℝ
  fMinus : ℝ
  f0 : ℝ
  hfPlus : 0 < fPlus
  hfMinus : 0 < fMinus
  hf0 : 0 < f0
  hprod : fPlus * fMinus = f0 ^ 2

variable (R : RecipDoppler)

/-- Rekonstruierter Geschwindigkeitsparameter β = (f₊ − f₋)/(f₊ + f₋). -/
noncomputable def betaRec : ℝ := (R.fPlus - R.fMinus) / (R.fPlus + R.fMinus)

/-- Rekonstruierter Lorentzfaktor γ = (f₊ + f₋)/(2·√(f₊·f₋)). -/
noncomputable def gammaRec : ℝ := (R.fPlus + R.fMinus) / (2 * Real.sqrt (R.fPlus * R.fMinus))

/-- Rekonstruierter Einheitskreisfaktor D = 2·√(f₊·f₋)/(f₊ + f₋) = 1/γ. -/
noncomputable def dRec : ℝ := 2 * Real.sqrt (R.fPlus * R.fMinus) / (R.fPlus + R.fMinus)

/-- Rekonstruierte Rapidität η = ½·log(f₊/f₋). -/
noncomputable def rapidityRec : ℝ := (1 / 2 : ℝ) * Real.log (R.fPlus / R.fMinus)

theorem fSum_pos : 0 < R.fPlus + R.fMinus := add_pos R.hfPlus R.hfMinus

/-- Aus der Produktidentität folgt √(f₊·f₋) = f₀. -/
theorem sqrt_fPlus_fMinus : Real.sqrt (R.fPlus * R.fMinus) = R.f0 := by
  rw [R.hprod, Real.sqrt_sq (le_of_lt R.hf0)]

theorem betaRec_lt_one : betaRec R < 1 := by
  unfold betaRec
  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])

theorem neg_one_lt_betaRec : -1 < betaRec R := by
  unfold betaRec
  rw [lt_div_iff₀ (fSum_pos R)]
  linarith [R.hfPlus]

theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩

theorem betaRec_mem_Icc : betaRec R ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (betaRec_mem_Ioo R)

/-- γ in der vereinfachten Form (f₊ + f₋)/(2·f₀). -/
theorem gammaRec_eq_div : gammaRec R = (R.fPlus + R.fMinus) / (2 * R.f0) := by
  unfold gammaRec
  rw [sqrt_fPlus_fMinus R]

/-- D in der vereinfachten Form 2·f₀/(f₊ + f₋). -/
theorem dRec_eq_div : dRec R = 2 * R.f0 / (R.fPlus + R.fMinus) := by
  unfold dRec
  rw [sqrt_fPlus_fMinus R]

theorem gammaRec_pos : 0 < gammaRec R := by
  rw [gammaRec_eq_div R]
  exact div_pos (fSum_pos R) (by linarith [R.hf0])

theorem dRec_pos : 0 < dRec R := by
  rw [dRec_eq_div R]
  exact div_pos (by linarith [R.hf0]) (fSum_pos R)

/-- Reziprozität der Rekonstruktion: D = 1/γ. -/
theorem dRec_eq_inv_gammaRec : dRec R = 1 / gammaRec R := by
  rw [gammaRec_eq_div R, dRec_eq_div R]
  field_simp [ne_of_gt (fSum_pos R), ne_of_gt R.hf0]

/-- Einheitskreisidentität in Frequenzform: β² + D² = 1. -/
theorem betaRec_sq_add_dRec_sq : betaRec R ^ 2 + dRec R ^ 2 = 1 := by
  unfold betaRec dRec
  rw [div_pow, div_pow, ← add_div, mul_pow,
    Real.sq_sqrt (le_of_lt (mul_pos R.hfPlus R.hfMinus))]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt (fSum_pos R)))]
  ring

/-- γ ≥ 1 (AM-GM auf f₊, f₋). -/
theorem one_le_gammaRec : 1 ≤ gammaRec R := by
  have hsqrt_mul : Real.sqrt (R.fPlus * R.fMinus) =
      Real.sqrt R.fPlus * Real.sqrt R.fMinus :=
    Real.sqrt_mul (le_of_lt R.hfPlus) R.fMinus
  have hsq1 : (Real.sqrt R.fPlus) ^ 2 = R.fPlus := Real.sq_sqrt (le_of_lt R.hfPlus)
  have hsq2 : (Real.sqrt R.fMinus) ^ 2 = R.fMinus := Real.sq_sqrt (le_of_lt R.hfMinus)
  have hamgm : 2 * Real.sqrt (R.fPlus * R.fMinus) ≤ R.fPlus + R.fMinus := by
    rw [hsqrt_mul]
    have hnonneg : 0 ≤ (Real.sqrt R.fPlus - Real.sqrt R.fMinus) ^ 2 := by positivity
    nlinarith
  rw [gammaRec_eq_div R]
  apply (one_le_div (by linarith [R.hf0] : 0 < 2 * R.f0)).mpr
  calc
    (2 : ℝ) * R.f0 = 2 * Real.sqrt (R.fPlus * R.fMinus) := by
      rw [sqrt_fPlus_fMinus R]
    _ ≤ R.fPlus + R.fMinus := hamgm

/-- Frequenzverhältnis aus β: (1 + β)/(1 − β) = f₊/f₋. -/
theorem ratio_eq : (1 + betaRec R) / (1 - betaRec R) = R.fPlus / R.fMinus := by
  have hsum : 0 < R.fPlus + R.fMinus := fSum_pos R
  have hnum : 1 + betaRec R = 2 * R.fPlus / (R.fPlus + R.fMinus) := by
    unfold betaRec
    field_simp [ne_of_gt hsum]
    ring
  have hden : 1 - betaRec R = 2 * R.fMinus / (R.fPlus + R.fMinus) := by
    unfold betaRec
    field_simp [ne_of_gt hsum]
    ring
  rw [hnum, hden]
  field_simp [ne_of_gt R.hfMinus, ne_of_gt hsum]

/-- Die rekonstruierte Rapidität ist der artanh von β. -/
theorem artanh_betaRec : Real.artanh (betaRec R) = rapidityRec R := by
  rw [Real.artanh_eq_half_log (betaRec_mem_Icc R)]
  unfold rapidityRec
  rw [ratio_eq R]

/-- β = tanh η: Geschwindigkeitsrekonstruktion aus der Rapidität. -/
theorem betaRec_eq_tanh_rapidity : betaRec R = Real.tanh (rapidityRec R) := by
  rw [← artanh_betaRec R, Real.tanh_artanh (betaRec_mem_Ioo R)]

/-- D = √(1 − β²). -/
theorem dRec_eq_sqrt_one_sub_betaRec_sq : dRec R = Real.sqrt (1 - betaRec R ^ 2) := by
  have hsq : 1 - betaRec R ^ 2 = dRec R ^ 2 := by
    linarith [betaRec_sq_add_dRec_sq R]
  rw [hsq, Real.sqrt_sq (le_of_lt (dRec_pos R))]

/-- γ = cosh η: Lorentzfaktor als hyperbolischer Kosinus der Rapidität. -/
theorem gammaRec_eq_cosh_rapidity : gammaRec R = Real.cosh (rapidityRec R) := by
  rw [← artanh_betaRec R, Real.cosh_artanh (betaRec_mem_Ioo R),
    ← dRec_eq_sqrt_one_sub_betaRec_sq R, dRec_eq_inv_gammaRec R]
  field_simp [ne_of_gt (gammaRec_pos R)]

/-- Doppler-Paar aus Frequenzverhältnis u > 0 und Referenzfrequenz f₀ > 0:
f₊ = f₀·u, f₋ = f₀/u (erfüllt die Produktidentität konstruktiv). -/
noncomputable def ofRatio (u f0 : ℝ) (hu : 0 < u) (hf0 : 0 < f0) : RecipDoppler where
  fPlus := f0 * u
  fMinus := f0 / u
  f0 := f0
  hfPlus := mul_pos hf0 hu
  hfMinus := div_pos hf0 hu
  hf0 := hf0
  hprod := by
    field_simp [ne_of_gt hu]

theorem betaRec_ofRatio (u f0 : ℝ) (hu : 0 < u) (hf0 : 0 < f0) :
    betaRec (ofRatio u f0 hu hf0) = (u ^ 2 - 1) / (u ^ 2 + 1) := by
  unfold betaRec ofRatio
  have hsum : f0 * u + f0 / u ≠ 0 := by positivity
  have hu2 : u ^ 2 + 1 ≠ 0 := by positivity
  field_simp [ne_of_gt hu, ne_of_gt hf0, hsum, hu2]

theorem gammaRec_ofRatio (u f0 : ℝ) (hu : 0 < u) (hf0 : 0 < f0) :
    gammaRec (ofRatio u f0 hu hf0) = (u ^ 2 + 1) / (2 * u) := by
  rw [gammaRec_eq_div]
  unfold ofRatio
  have h2u : 2 * u ≠ 0 := by positivity
  have h2f0 : 2 * f0 ≠ 0 := by positivity
  field_simp [ne_of_gt hu, ne_of_gt hf0, h2u, h2f0]

theorem rapidityRec_ofRatio (u f0 : ℝ) (hu : 0 < u) (hf0 : 0 < f0) :
    rapidityRec (ofRatio u f0 hu hf0) = Real.log u := by
  unfold rapidityRec ofRatio
  have hratio : (f0 * u) / (f0 / u) = u ^ 2 := by
    field_simp [ne_of_gt hu, ne_of_gt hf0]
  rw [hratio]
  rw [show u ^ 2 = u * u by ring, Real.log_mul (ne_of_gt hu) (ne_of_gt hu)]
  ring

/-- Positivität des Tick-Einheitskreisfaktors (Hilfssatz zur Brücke nach SSZ.V27). -/
theorem tickD_pos {nPlus nMinus : ℕ} (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus) :
    0 < SSZ.V27.tickD nPlus nMinus := by
  unfold SSZ.V27.tickD
  apply div_pos
  · have h : 0 < Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hnPlus) (by exact_mod_cast hnMinus))
    linarith
  · exact_mod_cast Nat.add_pos_left hnPlus nMinus

/-- Doppler-Paar aus diskreten Tick-Anzahlen: u = √(n₊/n₋). -/
noncomputable def ofTicks (nPlus nMinus : ℕ) (f0 : ℝ) (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus)
    (hf0 : 0 < f0) : RecipDoppler :=
  ofRatio (Real.sqrt ((nPlus : ℝ) / (nMinus : ℝ))) f0
    (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hnPlus) (by exact_mod_cast hnMinus))) hf0

/-- Brücke zur diskreten Rekonstruktion: die Frequenz-Rekonstruktion von β
reproduziert exakt `SSZ.V27.tickBeta`. -/
theorem betaRec_ofTicks (nPlus nMinus : ℕ) (f0 : ℝ) (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus)
    (hf0 : 0 < f0) :
    betaRec (ofTicks nPlus nMinus f0 hnPlus hnMinus hf0) = SSZ.V27.tickBeta nPlus nMinus := by
  unfold ofTicks
  rw [betaRec_ofRatio]
  unfold SSZ.V27.tickBeta
  have hu_sq : (Real.sqrt ((nPlus : ℝ) / (nMinus : ℝ))) ^ 2 = (nPlus : ℝ) / (nMinus : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hu_sq]
  have hnM : (nMinus : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hnMinus)
  field_simp [hnM]

/-- Brücke zur diskreten Rekonstruktion: die Frequenz-Rekonstruktion von D
reproduziert exakt `SSZ.V27.tickD` (über die Einheitskreisidentitäten). -/
theorem dRec_ofTicks (nPlus nMinus : ℕ) (f0 : ℝ) (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus)
    (hf0 : 0 < f0) :
    dRec (ofTicks nPlus nMinus f0 hnPlus hnMinus hf0) = SSZ.V27.tickD nPlus nMinus := by
  set R := ofTicks nPlus nMinus f0 hnPlus hnMinus hf0
  have hcircle := betaRec_sq_add_dRec_sq R
  rw [betaRec_ofTicks nPlus nMinus f0 hnPlus hnMinus hf0] at hcircle
  have htick := SSZ.V27.tick_unit_circle hnPlus hnMinus
  have hsq : dRec R ^ 2 = SSZ.V27.tickD nPlus nMinus ^ 2 := by linarith
  have hfactor : (dRec R - SSZ.V27.tickD nPlus nMinus) *
      (dRec R + SSZ.V27.tickD nPlus nMinus) = 0 := by nlinarith
  have hsum_ne : dRec R + SSZ.V27.tickD nPlus nMinus ≠ 0 := by
    linarith [dRec_pos R, tickD_pos hnPlus hnMinus]
  have hsub : dRec R - SSZ.V27.tickD nPlus nMinus = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hsum_ne
  linarith

/-- Brücke zur diskreten Rekonstruktion: die Frequenz-Rekonstruktion von γ
reproduziert exakt `SSZ.V27.tickGamma` (über D = 1/γ und D·γ = 1). -/
theorem gammaRec_ofTicks (nPlus nMinus : ℕ) (f0 : ℝ) (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus)
    (hf0 : 0 < f0) :
    gammaRec (ofTicks nPlus nMinus f0 hnPlus hnMinus hf0) = SSZ.V27.tickGamma nPlus nMinus := by
  set R := ofTicks nPlus nMinus f0 hnPlus hnMinus hf0
  have hd := dRec_ofTicks nPlus nMinus f0 hnPlus hnMinus hf0
  have hinv := dRec_eq_inv_gammaRec R
  rw [hd] at hinv
  have htick := SSZ.V27.tickD_mul_tickGamma hnPlus hnMinus
  have hgamma_pos : 0 < gammaRec R := gammaRec_pos R
  have h1 : SSZ.V27.tickD nPlus nMinus * gammaRec R = 1 := by
    rw [hinv]
    field_simp [ne_of_gt hgamma_pos]
  have hfactor : SSZ.V27.tickD nPlus nMinus * (gammaRec R - SSZ.V27.tickGamma nPlus nMinus) = 0 := by
    nlinarith
  have htickD_ne : SSZ.V27.tickD nPlus nMinus ≠ 0 := ne_of_gt (tickD_pos hnPlus hnMinus)
  have hsub := (mul_eq_zero.mp hfactor).resolve_left htickD_ne
  linarith

/-- Gemittelte Koordinatenzeit t̃ = (n₊ + n₋)/(2·f₀) aus Tick-Anzahlen und Referenzfrequenz. -/
noncomputable def tickMeanTime (nPlus nMinus : ℕ) (f0 : ℝ) : ℝ :=
  ((nPlus : ℝ) + (nMinus : ℝ)) / (2 * f0)

/-- Rekonstruierte Eigenzeit τ̃ = √(n₊·n₋)/f₀. -/
noncomputable def tickProperTime (nPlus nMinus : ℕ) (f0 : ℝ) : ℝ :=
  Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) / f0

/-- Rekonstruierte Schwingungszahl J̃ = √(n₊·n₋). -/
noncomputable def tickPhase (nPlus nMinus : ℕ) : ℝ := Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ))

/-- Eigenzeitrekonstruktion: τ̃ = t̃/γ (mit dem diskreten γ aus SSZ.V27). -/
theorem tickProperTime_eq_meanTime_div_tickGamma (nPlus nMinus : ℕ) (f0 : ℝ)
    (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus) (hf0 : 0 < f0) :
    tickProperTime nPlus nMinus f0 =
      tickMeanTime nPlus nMinus f0 / SSZ.V27.tickGamma nPlus nMinus := by
  unfold tickProperTime tickMeanTime SSZ.V27.tickGamma
  have hsqrt : 0 < Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hnPlus) (by exact_mod_cast hnMinus))
  have hsum : 0 < (nPlus : ℝ) + (nMinus : ℝ) := by exact_mod_cast Nat.add_pos_left hnPlus nMinus
  field_simp [ne_of_gt hf0, ne_of_gt hsqrt, ne_of_gt hsum]

/-- Phasenrekonstruktion: J̃ = f₀·τ̃. -/
theorem tickPhase_eq_f0_mul_tickProperTime (nPlus nMinus : ℕ) (f0 : ℝ) (hf0 : 0 < f0) :
    tickPhase nPlus nMinus = f0 * tickProperTime nPlus nMinus f0 := by
  unfold tickPhase tickProperTime
  field_simp [ne_of_gt hf0]

/-- Kombinierte Rekonstruktion: γ·τ̃ = t̃ mit dem frequenzrekonstruierten γ. -/
theorem gammaRec_mul_tickProperTime_eq_tickMeanTime (nPlus nMinus : ℕ) (f0 : ℝ)
    (hnPlus : 0 < nPlus) (hnMinus : 0 < nMinus) (hf0 : 0 < f0) :
    gammaRec (ofTicks nPlus nMinus f0 hnPlus hnMinus hf0) * tickProperTime nPlus nMinus f0 =
      tickMeanTime nPlus nMinus f0 := by
  rw [gammaRec_ofTicks nPlus nMinus f0 hnPlus hnMinus hf0]
  unfold SSZ.V27.tickGamma tickProperTime tickMeanTime
  have hsqrt : 0 < Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hnPlus) (by exact_mod_cast hnMinus))
  have hsum : 0 < (nPlus : ℝ) + (nMinus : ℝ) := by exact_mod_cast Nat.add_pos_left hnPlus nMinus
  field_simp [ne_of_gt hf0, ne_of_gt hsqrt, ne_of_gt hsum]

/-- Zahlenbeispiel (Vorgabe aus der Forschungsnotiz): n₊ = 16, n₋ = 4, f₀ = 10 Hz
ergibt β = 3/5, γ = 5/4, t̃ = 1 s, τ̃ = 4/5 s, J̃ = 8. -/
example : betaRec (ofTicks 16 4 10 (by norm_num) (by norm_num) (by norm_num)) = 3 / 5 := by
  rw [betaRec_ofTicks]
  unfold SSZ.V27.tickBeta
  norm_num

example : gammaRec (ofTicks 16 4 10 (by norm_num) (by norm_num) (by norm_num)) = 5 / 4 := by
  rw [gammaRec_ofTicks]
  unfold SSZ.V27.tickGamma
  norm_num

example : tickMeanTime 16 4 10 = 1 := by
  unfold tickMeanTime
  norm_num

example : tickProperTime 16 4 10 = 4 / 5 := by
  unfold tickProperTime
  norm_num

example : tickPhase 16 4 = 8 := by
  unfold tickPhase
  norm_num

/-! ## Dynamik-Erweiterung: zeitabhängige Frequenzen, Beschleunigung, Eigenzeitintegral

Erweiterung um die zeitabhängige Perspektive:
- Zeitabhängiges Doppler-Paar `DynRecipDoppler` (zu jedem Zeitpunkt t ein `RecipDoppler`).
- Koordinatenbeschleunigung (1D) aus der Quotientenregel:
  `dβ/dt = 2·(f₋·ḟ₊ − f₊·ḟ₋)/(f₊+f₋)²`, mit Lichtgeschwindigkeit `a = c·dβ/dt`.
- Rapiditätsform: `η̇ = ½·(ḟ₊/f₊ − ḟ₋/f₋)` und `dβ/dt = sech²η·η̇` mit `sech = 1/cosh`.
- Eigenzeitintegrand: `dRec = 2√(f₊·f₋)/(f₊+f₋) = 2f₀/(f₊+f₋) = 1/γ`, damit
  `τ = ∫ dRec dt = ∫ 2f₀/(f₊+f₋) dt` (Integranden-Gleichheit auf dem Intervall).

Scope (verbindlich): Differenzierbarkeit wird als `HasDerivAt`-Hypothese getragen;
die physikalische Interpretation (Messanordnung, Uhrenselektion, Signallaufzeit)
bleibt außerhalb. Die Konvergenz der diskreten Approximation ist weiterhin offen.
-/

open scoped intervalIntegral

/-- Zeitabhängiges reziprokes Doppler-Paar: zu jedem Zeitpunkt t ein `RecipDoppler`
(Produktidentität und Positivität gelten punktweise). -/
structure DynRecipDoppler where
  fPlus : ℝ → ℝ
  fMinus : ℝ → ℝ
  f0 : ℝ
  hf0 : 0 < f0
  hfPlus : ∀ t, 0 < fPlus t
  hfMinus : ∀ t, 0 < fMinus t
  hprod : ∀ t, fPlus t * fMinus t = f0 ^ 2

variable (D : DynRecipDoppler)

/-- Punktweise Instanz: zu jedem Zeitpunkt t ein `RecipDoppler`. -/
def atTime (t : ℝ) : RecipDoppler where
  fPlus := D.fPlus t
  fMinus := D.fMinus t
  f0 := D.f0
  hfPlus := D.hfPlus t
  hfMinus := D.hfMinus t
  hf0 := D.hf0
  hprod := D.hprod t

/-- Zeitabhängiger Geschwindigkeitsparameter β(t). -/
noncomputable def betaDyn : ℝ → ℝ := fun t => betaRec (atTime D t)

/-- Zeitabhängiger Lorentzfaktor γ(t). -/
noncomputable def gammaDyn : ℝ → ℝ := fun t => gammaRec (atTime D t)

/-- Zeitabhängiger Einheitskreisfaktor D(t) = 1/γ(t). -/
noncomputable def dDyn : ℝ → ℝ := fun t => dRec (atTime D t)

/-- Zeitabhängige Rapidität η(t). -/
noncomputable def rapidityDyn : ℝ → ℝ := fun t => rapidityRec (atTime D t)

theorem betaDyn_eq_tanh_rapidityDyn (t : ℝ) : betaDyn D t = Real.tanh (rapidityDyn D t) :=
  betaRec_eq_tanh_rapidity (atTime D t)

theorem gammaDyn_eq_cosh_rapidityDyn (t : ℝ) : gammaDyn D t = Real.cosh (rapidityDyn D t) :=
  gammaRec_eq_cosh_rapidity (atTime D t)

theorem dDyn_eq_inv_gammaDyn (t : ℝ) : dDyn D t = 1 / gammaDyn D t :=
  dRec_eq_inv_gammaRec (atTime D t)

/-- Koordinatenbeschleunigung (1D) aus der Quotientenregel:
`dβ/dt = 2·(f₋·ḟ₊ − f₊·ḟ₋)/(f₊+f₋)²`. -/
theorem hasDerivAt_betaDyn (t dp dm : ℝ) (hp : HasDerivAt D.fPlus dp t)
    (hm : HasDerivAt D.fMinus dm t) :
    HasDerivAt (betaDyn D)
      (2 * (D.fMinus t * dp - D.fPlus t * dm) / (D.fPlus t + D.fMinus t) ^ 2) t := by
  unfold betaDyn betaRec atTime
  have hsum : D.fPlus t + D.fMinus t ≠ 0 := ne_of_gt (add_pos (D.hfPlus t) (D.hfMinus t))
  convert (hp.sub hm).div (hp.add hm) hsum using 1
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Koordinatenbeschleunigung mit Lichtgeschwindigkeit c: `a = c·dβ/dt`. -/
theorem hasDerivAt_coordAccel (c t dp dm : ℝ) (hp : HasDerivAt D.fPlus dp t)
    (hm : HasDerivAt D.fMinus dm t) :
    HasDerivAt (fun t => c * betaDyn D t)
      (c * (2 * (D.fMinus t * dp - D.fPlus t * dm) / (D.fPlus t + D.fMinus t) ^ 2)) t :=
  (hasDerivAt_betaDyn D t dp dm hp hm).const_mul c

/-- Rapiditätsänderungsrate: `η̇ = ½·(ḟ₊/f₊ − ḟ₋/f₋)`. -/
theorem hasDerivAt_rapidityDyn (t dp dm : ℝ) (hp : HasDerivAt D.fPlus dp t)
    (hm : HasDerivAt D.fMinus dm t) :
    HasDerivAt (rapidityDyn D)
      ((1 / 2 : ℝ) * (dp / D.fPlus t - dm / D.fMinus t)) t := by
  unfold rapidityDyn rapidityRec atTime
  have hm0 : D.fMinus t ≠ 0 := ne_of_gt (D.hfMinus t)
  have hp0 : D.fPlus t ≠ 0 := ne_of_gt (D.hfPlus t)
  have hlog := (hp.div hm hm0).log (div_ne_zero hp0 hm0)
  convert hlog.const_mul (1 / 2 : ℝ) using 1
  simp only [Pi.div_apply]
  field_simp [hp0, hm0]

/-- Sekans hyperbolicus: `sech x = 1/cosh x`. -/
noncomputable def sech (x : ℝ) : ℝ := 1 / Real.cosh x

theorem sech_sq_eq_one_sub_tanh_sq (x : ℝ) : sech x ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  unfold sech
  rw [div_pow, div_pow]
  field_simp [ne_of_gt (Real.cosh_pos x)]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

/-- Kettenregel für tanh: `d/dt tanh(f(t)) = sech²(f(t))·f'(t)`. -/
theorem hasDerivAt_tanh_chain {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => Real.tanh (f t)) (sech (f t) ^ 2 * f') t := by
  have h := hf.sinh.div hf.cosh (ne_of_gt (Real.cosh_pos (f t)))
  have hfun : (fun t => Real.tanh (f t)) = (fun t => Real.sinh (f t) / Real.cosh (f t)) := by
    funext s
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  convert h using 1
  unfold sech
  have hcs' : f' * (Real.cosh (f t) ^ 2 - Real.sinh (f t) ^ 2) = f' := by
    rw [Real.cosh_sq_sub_sinh_sq (f t), mul_one]
  field_simp [ne_of_gt (Real.cosh_pos (f t))]
  nlinarith

/-- Beschleunigung in Rapiditätsform: `dβ/dt = sech²η·η̇`. -/
theorem hasDerivAt_betaDyn_sech (t dp dm : ℝ) (hp : HasDerivAt D.fPlus dp t)
    (hm : HasDerivAt D.fMinus dm t) :
    HasDerivAt (betaDyn D)
      (sech (rapidityDyn D t) ^ 2 * ((1 / 2 : ℝ) * (dp / D.fPlus t - dm / D.fMinus t))) t := by
  have hfun : betaDyn D = fun t => Real.tanh (rapidityDyn D t) := by
    funext s
    exact betaDyn_eq_tanh_rapidityDyn D s
  rw [hfun]
  exact hasDerivAt_tanh_chain (hasDerivAt_rapidityDyn D t dp dm hp hm)

/-- Koordinatenbeschleunigung in Rapiditätsform: `a = c·sech²η·η̇`. -/
theorem hasDerivAt_coordAccel_sech (c t dp dm : ℝ) (hp : HasDerivAt D.fPlus dp t)
    (hm : HasDerivAt D.fMinus dm t) :
    HasDerivAt (fun t => c * betaDyn D t)
      (c * (sech (rapidityDyn D t) ^ 2 *
        ((1 / 2 : ℝ) * (dp / D.fPlus t - dm / D.fMinus t)))) t :=
  (hasDerivAt_betaDyn_sech D t dp dm hp hm).const_mul c

/-- Eigenzeitintegrand: `dRec(t) = 2√(f₊f₋)/(f₊+f₋) = 1/γ(t)`. -/
noncomputable def properTimeIntegrand : ℝ → ℝ := dDyn D

theorem properTimeIntegrand_eq (t : ℝ) :
    properTimeIntegrand D t = 2 * D.f0 / (D.fPlus t + D.fMinus t) :=
  dRec_eq_div (atTime D t)

theorem properTimeIntegrand_eq_inv_gammaDyn (t : ℝ) :
    properTimeIntegrand D t = 1 / gammaDyn D t :=
  dRec_eq_inv_gammaRec (atTime D t)

/-- Eigenzeitintegral: `τ = ∫_a^b dRec dt = ∫_a^b 2f₀/(f₊+f₋) dt`
(Integranden sind auf dem Intervall gleich; es werden keine Grenzwerte vertauscht). -/
theorem integral_properTime_eq (a b : ℝ) :
    (∫ t in a..b, properTimeIntegrand D t) = ∫ t in a..b, 2 * D.f0 / (D.fPlus t + D.fMinus t) := by
  apply intervalIntegral.integral_congr
  intro t ht
  exact properTimeIntegrand_eq D t

end SSZ.V26.Freq
