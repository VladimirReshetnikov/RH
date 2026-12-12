import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaUnwrappedFourierPhase
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearRemainder

/-! The actual wrapped additive phase has the local linear term with
the original half-Gamma pi observation. The phase clock and the pi
coefficient clock advance independently. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPhaseLinear

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialLinearRemainder (original_constant_exponential_linear_remainder)
open GaussianExponentialRadiusIndependence (same_input_precision input_widen)
open GaussianExponentialReference (unit_monotone)
open GaussianFourierPhasePoint (point point_bound)
open GaussianFourierPhaseIncrement (phase)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedInverseRate (rateNumerator rateDenominator)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qadd ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianSignedNameExponentialOrder (constant_input)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaFrozenFourierPhase (frozen_fourier_phase originalPhase)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPiFrozenArgument (scaleRadius)
open TwistThetaUnwrappedFourierPhase (machin_unwrapped_phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def angleNumerator (h g : PTm n) := (two*g)*piNumerator h
def angleDenominator (h P : PTm n) := P*piDenominator h

def budget (x : PTm n) :=
  ((one+C*two)+two)+(factor (scaleRadius (two*one) x)*(two*one)+two)+two

private theorem frozen_near (t h g P x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] le (two*g) ((two*one)*P))
    (hh : Γ ⊢[PRAAx] le t h) :
    let R := scaleRadius (two*one) x
    Γ ⊢[PRAAx] distanceBounded (originalPhase false t (two*g) P (two*one) x)
      (phase false t R (angleNumerator h g) (angleDenominator h P))
      (factor R*(two*one)+two) (unit t) := by
  intro R
  let U := unit t
  let H := unit h
  let M := factor R*(two*one)
  have frozen := frozen_fourier_phase false t t h (two*g) P (two*one) x hP cap
  have paid : Γ ⊢[PRAAx] le ((rateNumerator M H t t)*U) ((M+two)*rateDenominator H t t) := by
    change Γ ⊢[PRAAx] le ((M*U*U+H*(U+U))*U) ((M+two)*(H*U*U))
    ipra_le 𝔞 M*(𝔞 U)^2*sl (unit_monotone hh)
  have hU := unit_positive (Γ := Γ) t
  have hH := unit_positive (Γ := Γ) h
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ hH hU) hU)
    hU paid frozen

private theorem small_angle (h g P : PTm n) (hg : Γ ⊢[PRAAx] le (num 8*g) P) :
    Γ ⊢[PRAAx] le (angleNumerator h g) (angleDenominator h P) := by
  let Q := piDenominator h
  let G := piNumerator h
  have upper := pi_sample_upper (Γ := Γ) h
  change Γ ⊢[PRAAx] le ((two*g)*G) (P*Q)
  ipra_le 𝔞 Q*sl hg+2*𝔞 g*sl upper

private theorem phase_reference (p t h g P x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hg : Γ ⊢[PRAAx] le (num 8*g) P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h) :
    let A := angleNumerator h g
    let B := angleDenominator h P
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem g P))
      (GaussianRadiusExponentialName.sample constantF one t (point false A B)) (budget x) (unit t) := by
  intro A B
  let z := point false A B
  let R := scaleRadius (two*one) x
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hP (pi_guard h).andE₁
  have hR : Γ ⊢[PRAAx] le one R :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (le_refl one))
      (GaussianNameBounds.U_positive _ _)
  have hU := unit_positive (Γ := Γ) t
  have cap : Γ ⊢[PRAAx] le g (one*P) := by ipra_le sl hg+7*𝔞 g
  have wide : Γ ⊢[PRAAx] le (two*g) ((two*one)*P) := le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two cap)
  have phi := machin_unwrapped_phase p t g P one x x hP cap hp
  have core := frozen_near t h g P x hP wide hh
  have small := small_angle h g P hg
  have zUnit := point_bound false A B one one hB (le_refl one)
    (le_congr (one_mul A).eqSymm (one_mul B).eqSymm small)
  have input := constant_input z one zUnit
  have recode := same_input_precision constantF R one z t (input_widen constantF one R z input hR) input
  exact distance_triangle_same _ _ _ _ _ _ hU
    (distance_triangle_same _ _ _ _ _ _ hU phi core) recode

/-- A small wrapped phase has the literal frozen-pi linear term.
The dyadic part pays the independent phase and pi observations. -/
theorem positive_step (p t h g P x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hg : Γ ⊢[PRAAx] le (num 8*g) P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h) :
    let A := angleNumerator h g
    let B := angleDenominator h P
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (rem g P)) (qadd qone (point false A B))
      ((A*A)*unit t+budget x*(B*B)) ((B*B)*unit t) := by
  intro A B
  let z := point false A B
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hP (pi_guard h).andE₁
  have edge := phase_reference p t h g P x hP hg hp hh
  have zBound := point_bound false A B A B hB hB (le_congr (mul_comm _ _) (.eqRefl _) (le_refl (A*B)))
  have can := ofGaussian_canonical (Γ := Γ) (GaussianFourierPhasePoint.native false A) B hB
  have linear := original_constant_exponential_linear_remainder z A B t hB (small_angle h g P hg) zBound can
  have all := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _
    (unit_positive t) (Common.one_le_mul _ _ hB hB) edge linear
  exact distance_congr (.eqRefl _) (.eqRefl _) (add_comm _ _) (mul_comm _ _) all

#print axioms positive_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPhaseLinear
