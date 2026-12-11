import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenModeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFourierModeClock

/-! Remove the Cesàro weights at an arbitrary conductor residue.
The same reciprocal head bound applies to both character parities. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierPeriodization (period)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaEvenFejerCofinal (precision synthesis_at_residue)
open TwistThetaEvenModeAssembly (synthesis_model)
open TwistThetaEvenModeDecay (modelPrefix unweighted)
open TwistThetaFejerCofinalInputs (head modes)
open TwistThetaFourierModeClock (mode_clock_paid)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaFrozenGaussianTails (parameters_positive massCap frozen_mass_bound)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOddModeDecay (cap cap_pays)
open TwistThetaPeriodizedCofinalFourier (grid phaseClock piClock)
open TwistThetaPeriodizedCofinalModels (body scheduledData coefficient_models)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accuracyFloor (t J d : PTm n) : PTm n :=
  head t d+num 28*head t d*unit t+exponent (two*num 9*J) t

theorem prefix_at (p t a F j U V L N h x y r : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (ordered : Γ ⊢[PRAAx] le U V) (range : Γ ⊢[PRAAx] le V (L*(F*U)))
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] lt r F)
    (hN : Γ ⊢[PRAAx] le one N) (before : Γ ⊢[PRAAx] le N (F*j))
    (tail : Γ ⊢[PRAAx] le (cap F L*unit t) N)
    (early : Γ ⊢[PRAAx] le (two*N*N*cap F L*unit t) (F*j)) :
    let J := F*j
    let c := numerator h (F*U)*numerator h (F*U)
    let d := denominator h V*denominator h V
    let g := grid a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    (Γ ⊢[PRAAx] le (modes t c d) J) →
    (Γ ⊢[PRAAx] le (accuracyFloor t J d) a) →
    (Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) p) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) p) →
    (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] distanceBounded (period g.clock c d F g.height r)
      (modelPrefix p F r N (scheduledData a J c d x)) (num 12) (unit t)) := by
  intro J c d g P hm ha roots fourier hp
  let u := (g.spatialDenominator*g.spatialPanels)*j
  let q := piClock a J c d x
  let e := two*piNumerator q
  let b := piDenominator q
  let Z := initialReference g.cutoff c d
  let z := scheduledData a J c d x
  have hV := le_trans hU ordered
  have hX := positive_product F U hF hU
  have hJ := le_trans hN before
  ipra_rcases parameters_positive h (F*U) V hX hV as ⟨hc, hd⟩
  have funds : Γ ⊢[PRAAx] le (two*num 9*J*unit t) (unit a) :=
    le_trans (query_budget _ _) (dyadic_monotone _ a (le_trans (le_add_left _ _) ha))
  ipra_rcases synthesis_at_residue p t a F j c d x r hc hd hF hj hr hm (le_trans (le_add_right _ _) ha) hp
    as ⟨size, hu, inside, first⟩
  have models := coefficient_models p a J c d x y hJ hc hd (le_trans hJ inside) fourier
  have second := synthesis_model body p g.clock t c d P J g.height F u r z (num 9) (unit a)
    hJ inside hF hu size (le_of_lt hr) roots (unit_positive a) models funds
  have hb : Γ ⊢[PRAAx] le one b := (pi_guard q).andE₁
  have low : Γ ⊢[PRAAx] le b e := by
    have min : Γ ⊢[PRAAx] le (two*b) (piNumerator q) := (pi_guard q).andE₂
    ipra_le! with [min] using [e]
  have amp := frozen_mass_bound g.cutoff h (F*U) V x L hX hV range
  have paid : Γ ⊢[PRAAx] le (num 32*massCap L*c) (cap F L*d) :=
    le_trans (by ipra_le!) (cap_pays h F (F*U) V L (mul_le_mul_left F ordered))
  have third := unweighted p g.clock F r e b c d Z t J N (massCap L) (cap F L)
    hF roots hb low hc hd (mode_clock_paid a J c d x hd) amp paid hN before tail early
  have ht := unit_positive (Γ := Γ) t
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ ht first (distance_triangle_same _ _ _ _ _ _ ht second third))

#print axioms prefix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalPrefix
