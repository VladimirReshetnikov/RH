import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaFrozenKernel
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.Cutoffs.GaussianEulerQuadraticEnclosingCompact
import IPRADerivations.Core.OrderTactics

/-!
# Compact quadratic Gamma approximation with a fixed Pi-independent interval

The original Pi samples have one common lower and upper rational bound.
These bounds choose the compact interval before choosing the Pi precision
for the literal theta rows.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenCompact

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerCompactExhaustion (budget denominator)
open GaussianEulerQuadraticKernelCompactName (nameF data)
open GaussianEulerSquareFactorInverse (inverseFactorF inverseFactorData)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaIntegralCutoffs (etaDen top)
open GaussianNameBounds (U)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedMultiplyRate (sampleBound)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalMetric (bounded)
open GaussianRationalQuadratureSquarePartition (lowerNumerator widthNumerator intervalDenominator)
open TwistThetaGammaFrozenKernel (factorF factorData)
open TwistThetaGammaPiLog (piF piCap pi_source)
open TwistThetaGammaPiScale (scaleF scaleData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "c" => TwistThetaGammaFrozenPiScale.numerator
local notation "d" => TwistThetaGammaFrozenPiScale.denominator

def inverseCap (z R B : PTm n) : PTm n := U scaleF (scaleData R (ofGaussian z B))+num 3
def tailIndex (s z R B A : PTm n) : PTm n := exponent (inverseCap z R B*budget A R) s
def timeDenominator (k A R : PTm n) : PTm n := piCap*etaDen k A R
def timeWidth (E T : PTm n) : PTm n := monus (E*T) one
def freezeClock (s z R B A : PTm n) : PTm n :=
  TwistThetaGammaFrozenPiScale.frozenClock zero R (ofGaussian z B)+TwistThetaGammaFrozenKernel.frozenClock s z R B A

private theorem pi_ratio (i : PTm n) : Γ ⊢[PRAAx] le (d i) (c i) ⋏ le (c i) (piCap*d i) := by
  have ratio := (GaussianNamedPositiveLogarithm.decoded_domain piF i zero one piCap (pi_source (Γ := Γ))).andE₂
  exact .andI (le_congr (.eqRefl _) (by ipra_ring) ratio.andE₁) ratio.andE₂

theorem time_denominator_positive (k A R : PTm n) : Γ ⊢[PRAAx] le one (timeDenominator k A R) :=
  Common.one_le_mul _ _ (GaussianNameBounds.U_positive piF zero) (GaussianGammaIntegralCutoffs.eta_den_positive k A R)

private theorem top_at_least_two (k A R : PTm n) : Γ ⊢[PRAAx] le two (top k A R) := by
  ipra_le! with [GaussianGammaIntegralCutoffs.height_positive (Γ := Γ) k A R] using [top]

/-- The same compact interval works at every eligible frozen Pi query.
The cutoffs may extend outward from the computed endpoints `1/E` and `T`. -/
theorem enclosing_source (i k z R B A E T : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A)
    (hE : Γ ⊢[PRAAx] le (timeDenominator k A R) E)
    (hT : Γ ⊢[PRAAx] le (top k A R) T) : Γ ⊢[PRAAx]
    GaussianEulerQuadraticEnclosingCompact.source k z R B A (c i) (d i) one (timeWidth E T) E T := by
  let C := timeWidth E T
  have ratio := pi_ratio (Γ := Γ) i
  have domain := TwistThetaGammaFrozenPiScale.frozen_domain (Γ := Γ) i
  have hE₀ := le_trans (time_denominator_positive k A R) hE
  have hT₂ := le_trans (top_at_least_two k A R) hT
  have hT₀ := le_trans Common.one_le_two hT₂
  have wide : Γ ⊢[PRAAx] le two (E*T) := by ipra_le! with [hT₂, hE₀]
  have width : Γ ⊢[PRAAx] one+C ≐ E*T :=
    (eq_add_of_le (le_trans Common.one_le_two wide)).eqSymm
  have hC : Γ ⊢[PRAAx] le one C := by ipra_le! with [wide, width]
  have disk := hs.andE₁.andE₂.andE₁
  have interval : Γ ⊢[PRAAx] GaussianEulerCompactAdditivity.intervalSource z R B one C E T :=
    .andI (.andI disk.andE₁ (.andI hE₀ disk.andE₂))
      (.andI (le_refl one) (le_congr width.eqSymm (.eqRefl _) (le_refl (E*T))))
  have left₀ : Γ ⊢[PRAAx] le (c i*etaDen k A R) (d i*E) := by
    have first := mul_le_mul_right (etaDen k A R) ratio.andE₂
    exact le_trans first (le_congr (by unfold timeDenominator; ipra_ring) (.eqRefl _)
      (mul_le_mul_left (d i) hE))
  have left : Γ ⊢[PRAAx] le (lowerNumerator (c i) one*etaDen k A R) (intervalDenominator (d i) E) := by
    ipra_le! with [left₀, hE₀] using [lowerNumerator, intervalDenominator]
  have upper₀ : Γ ⊢[PRAAx] le (d i*top k A R) (c i*(T*T)) := by
    have first := Common.mul_le_mul ratio.andE₁ hT
    ipra_le! with [first,hT₀]
  have square : Γ ⊢[PRAAx] lowerNumerator (c i) one+widthNumerator (c i) one C ≐ c i*((E*T)*(E*T)) :=
    (by unfold lowerNumerator widthNumerator; ipra_ring : Γ ⊢[PRAAx]
      lowerNumerator (c i) one+widthNumerator (c i) one C ≐ c i*((one+C)*(one+C))).eqTrans
      (congrMul (.eqRefl _) (congrMul width width))
  have upper : Γ ⊢[PRAAx] le (top k A R*intervalDenominator (d i) E)
      (lowerNumerator (c i) one+widthNumerator (c i) one C) :=
    le_congr (by unfold intervalDenominator; ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx]
      (c i*(T*T))*(E*E) ≐ c i*((E*T)*(E*T))).eqTrans square.eqSymm) (mul_le_mul_right (E*E) upper₀)
  exact .andI hs (.andI (.andI interval domain) (.andI hC (.andI left upper)))

private theorem half_plane_disk (z R B A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A) :
    Γ ⊢[PRAAx] bounded (ofGaussian z B) R one := by
  have chart := hs.andE₁.andE₂.andE₁
  apply GaussianRationalMetric.bounded_of_cleared _ z B R one chart.andE₁ (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents z B chart.andE₁)
  exact le_congr (by ipra_ring) (by ipra_ring) chart.andE₂

private theorem inverse_sample_cap (s i z R B A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A)
    (hp : Γ ⊢[PRAAx] le (freezeClock s z R B A) i) : Γ ⊢[PRAAx]
    sampleBound inverseFactorF (inverseFactorData z B (c i) (d i)) (inverseCap z R B) := by
  let w := ofGaussian z B
  have hw := half_plane_disk z R B A hs
  have hk : Γ ⊢[PRAAx] le (TwistThetaGammaFrozenPiScale.frozenClock zero R w) i :=
    le_trans (le_add_right _ _) hp
  have near := TwistThetaGammaFrozenPiScale.original_scale_rate zero i z R B hs.andE₁.andE₂.andE₁.andE₁ hw hk
  exact GaussianEulerNamedPowerScalingPowerFrozen.frozen_sample_bound scaleF inverseFactorF (scaleData R w) _ zero
    (TwistThetaGammaFrozenPiScale.scale_regular R w hw) near

/-- The original Gamma factor and the compact Gaussian integral at an
enclosing interval differ by at most two units at precision `s`. -/
theorem original_compact_factor_rate (s i z R B A E T : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A)
    (hE : Γ ⊢[PRAAx] le (timeDenominator (tailIndex s z R B A) A R) E)
    (hT : Γ ⊢[PRAAx] le (top (tailIndex s z R B A) A R) T)
    (hp : Γ ⊢[PRAAx] le (freezeClock s z R B A) i) : Γ ⊢[PRAAx]
    independentRate nameF factorF (data z R B (c i) (d i) one (timeWidth E T) E T)
      (factorData z R B A) two (unit s) := by
  let M := inverseCap z R B
  let k := tailIndex s z R B A
  let C := timeWidth E T
  let K := GaussianEulerQuadraticImproperKernel.nameF
  let u := GaussianEulerQuadraticImproperKernel.data z R B A (c i) (d i)
  let v := data z R B (c i) (d i) one C E T
  let f := factorData z R B A
  have hDen := unit_positive (Γ := Γ) (k+num 6)
  have image := enclosing_source i k z R B A E T hs hE hT
  have estimate := GaussianEulerQuadraticEnclosingCompact.original_compact_rate k z R B A
    (c i) (d i) one C E T M image (inverse_sample_cap s i z R B A hs hp)
  have pay : Γ ⊢[PRAAx] le ((M*budget A R)*unit s) (denominator k) :=
    le_trans (query_budget (M*budget A R) s)
    (GaussianExponentialReference.unit_monotone (Γ := Γ) (le_add_right k (num 6)))
  have left := GaussianNamedRateRadius.weaken nameF K v u (M*budget A R) (denominator k) one (unit s)
    hDen (unit_positive s) (le_congr (.eqRefl _) (by ipra_ring) pay) estimate
  have atPi := TwistThetaGammaFrozenKernel.original_kernel_rate s i z R B A hs
    (le_trans (le_add_left _ _) hp)
  have right := GaussianNamedRateComposition.symmetric factorF K f u one (unit s) (unit_positive s) atPi
  have joined := GaussianNamedRateComposition.same_denominator nameF K factorF v u f one (unit s) one
    (unit_positive s) left right
  exact GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ two _ (by ipra_ring) (.eqRefl _) joined

#print axioms enclosing_source
#print axioms original_compact_factor_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenCompact
