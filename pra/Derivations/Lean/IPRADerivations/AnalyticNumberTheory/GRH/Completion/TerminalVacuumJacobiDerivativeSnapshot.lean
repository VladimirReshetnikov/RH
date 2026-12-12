import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSnapshot

/-! A fixed prefix of the original complex Fourier derivative is stable
when every primitive observation clock is advanced independently. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeSnapshot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianExponentialReference (unit_monotone)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhasePoint (point point_bound subst_point)
open GaussianGammaHalfPiName (nameF sample_at grid_coherence)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_two_errors)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiDerivativeRows
open TerminalVacuumJacobiDerivativeTail (slope_bound)
open TerminalVacuumJacobiFrequencyDecay (frequency frequency_upper)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare radialCorrection)
open TerminalVacuumJacobiGaugeSnapshot (sampleBudget subst_sampleBudget sample_bound)
open TerminalVacuumJacobiHorizontalSlope (slope)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNativeSlope (sign_cases slope_read signedSlope)
open TerminalVacuumJacobiSnapshotWindow
  (limit subst_limit subst_numerator subst_denominator)
open TerminalVacuumJacobiSummand (wave halfIndex)
open TerminalVacuumJacobiWaveRange (upper_argument)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def radialCap (N K H : PTm n) := limit N K*limit N K+num 4*(H*H)
def frequencyCap (B K : PTm n) := two*(K+num 3+B)
def rowBudget (N K H B d : PTm n) :=
  two*(frequencyCap B K*(num 4*sampleBudget (radialCap N K H) d+num 4*C))

ipra_subst radialCap
ipra_subst frequencyCap
ipra_subst rowBudget [pw]

private theorem slope_factor (negative : Bool) (h A x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.qmul (point negative A one) (ap2 nameF h x) ≐ slope negative h A := by
  let B := piDenominator h
  let P := piNumerator h
  have hB := (pi_guard (Γ := Γ) h).andE₁
  have read := qmul_congr (.eqRefl (point negative A one))
    ((pi_sample_at h x).eqTrans (fraction_is_radius_point P B hB).eqSymm)
  have scale := point_scale negative A one P B (le_refl one) hB
  have rest : Γ ⊢[PRAAx] point negative (A*P) (one*B) ≐ point negative (A*P) B := by
    ipra_congr (point negative (var 0) (var 1) : PTm 2) with [.eqRefl _, one_mul _] using [subst_point]
  exact read.eqTrans (scale.eqTrans rest)

private theorem slope_same_sign (negative : Bool) (r s A x t : PTm n)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] distanceBounded (slope negative r A) (slope negative s A) (A*two) (unit t) := by
  have whole := distance_congr (Γ := Γ) (sample_at r x).eqSymm (sample_at s x).eqSymm (.eqRefl _) (.eqRefl _)
    (grid_coherence r s)
  have pi := distance_two_errors _ _ _ _ _ (unit_positive r) (unit_positive s) (unit_positive t)
    (unit_monotone hr) (unit_monotone hs) whole
  have norm := point_bound (Γ := Γ) negative A one A one (le_refl one) (le_refl one) (by ipra_le!)
  exact distance_congr (slope_factor negative r A x) (slope_factor negative s A x) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive t) norm pi)

/-- The actual signed derivative slope is stable at any two later π
snapshots, with only the integer frequency multiplying the error. -/
theorem slope_close (r s x t : PTm n) (f : ZT n) (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] distanceBounded (signedSlope r f) (signedSlope s f) (zabs f*two) (unit t) := by
  refine .orE (sign_cases f) ?_ ?_
  · exact distance_congr (slope_read false r _ f Prf.hyp0).eqSymm (slope_read false s _ f Prf.hyp0).eqSymm
      (.eqRefl _) (.eqRefl _) (slope_same_sign false r s (zabs f) x t hr.wk hs.wk)
  · exact distance_congr (slope_read true r _ f Prf.hyp0).eqSymm (slope_read true s _ f Prf.hyp0).eqSymm
      (.eqRefl _) (.eqRefl _) (slope_same_sign true r s (zabs f) x t hr.wk hs.wk)

private theorem radial_guard (back : Bool) (N K H j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] le (radialSquare N H b (mode back N b j)) (radialCap N K H) := by
  let W := zabs (wave N b (mode back N b j))
  have hW : Γ ⊢[PRAAx] le W (limit N K) :=
    le_trans (upper_argument back N j b hN) (mul_le_mul_left _ (add_le_add_right _ hj))
  change Γ ⊢[PRAAx] le (W*W+num 4*monus (H*H) (zabs b*zabs b)) (radialCap N K H)
  exact Common.add_le_add (Common.mul_le_mul hW hW) (mul_le_mul_left _ (Common.monus_le_self _ _))

private theorem sample_close (back : Bool) (p p' q q' N d r s H B K x j t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] le j K)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded
      (derivativeSample p q N (numerator d r) (denominator r) H r a b (mode back N b j))
      (derivativeSample p' q' N (numerator d s) (denominator s) H s a b (mode back N b j))
      (frequencyCap B K*(num 4*sampleBudget (radialCap N K H) d+num 4*C)) (unit t) := by
  let i := mode back N b j
  let f := halfIndex i
  let z := frequency back N j b
  let D := sampleBudget (radialCap N K H) d
  have hF : Γ ⊢[PRAAx] le z (frequencyCap B K) := by
    have raw := frequency_upper back N B j b hN band
    exact le_trans raw (by unfold frequencyCap; ipra_le 2*sl hj)
  have obs := TerminalVacuumJacobiGaugeSnapshot.sample_close p p' q q' N d r s H (radialCap N K H) x t a b i hN hd
    (radial_guard back N K H j b hN hj) hr hs hq hq' hp hp'
  have sObs := slope_close r s x t f hr hs
  have sBound := slope_bound (Γ := Γ) r f
  have pure := sample_bound p' q' N (numerator d s) (denominator s) H a b i hN (coefficient_range d s hd).andE₁
  have paired := product_distance _ _ _ _ _ _ _ _ _ (unit_positive t) obs sObs sBound pure
  have paid : Γ ⊢[PRAAx] le (((D*(num 4*z))+(two*C)*(z*two))*unit t)
      ((frequencyCap B K*(num 4*D+num 4*C))*unit t) := by
    ipra_le (4*𝔞 D+4*𝔞(C))*𝔞(unit t)*sl hF
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) (unit_positive t) paid paired

/-- The entire finite derivative prefix agrees across independently
refined phase, Gaussian, and common CM/π coefficient observations. -/
theorem window_close (p p' q q' N d r s H B K x t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded
      (derivativeWindow p q N (numerator d r) (denominator r) H r K a b)
      (derivativeWindow p' q' N (numerator d s) (denominator s) H s K a b)
      (K*rowBudget N K H B d) (unit t) := by
  ipra_qsum_dist (rowBudget N K H B d) (unit t) [hj] with [hN,hd,band,hr,hs,hq,hq',hp,hp'] using
    [derivativeWindow,subst_derivativeData,subst_rowBudget,subst_unit,subst_numerator,subst_denominator,subst_phasePrecisionFloor]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have atSign (back : Bool) := sample_close back (sh p) (sh p') (sh q) (sh q') (sh N) (sh d) (sh r) (sh s)
    (sh H) (sh B) (sh K) (sh x) j (sh t) (w a) (w b) hN hd band (le_of_lt hj) hr hs hq hq' hp hp'
  have paired := qsum_distance_add_same (unit_positive (sh t)) (atSign false) (atSign true)
  have left := derivative_body_at (Γ := Δ) (sh p) (sh q) (sh N) (numerator (sh d) (sh r)) (denominator (sh r))
    (sh H) (sh r) j (w a) (w b)
  have right := derivative_body_at (Γ := Δ) (sh p') (sh q') (sh N) (numerator (sh d) (sh s)) (denominator (sh s))
    (sh H) (sh s) j (w a) (w b)
  change Δ ⊢[PRAAx] distanceBounded _ _ (rowBudget (sh N) (sh K) (sh H) (sh B) (sh d)) (unit (sh t))
  exact distance_congr left.eqSymm right.eqSymm (by unfold rowBudget; ipra_ring) (.eqRefl _) paired

#print axioms slope_close
#print axioms window_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDerivativeSnapshot
