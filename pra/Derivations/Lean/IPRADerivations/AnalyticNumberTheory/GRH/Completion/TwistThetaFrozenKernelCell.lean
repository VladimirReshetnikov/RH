import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianFrozenDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation
import IPRADerivations.Analysis.Euler.Logarithms.Compact.GaussianEulerLogarithmicInputProperness
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.Kernels.GaussianEulerQuadraticKernelCompactName
import IPRADerivations.Analysis.Gamma.Names.GaussianNamedGammaSineModulation
import IPRADerivations.Core.LogicTactics

/-!
# Original parity-weighted theta cells and the quadratic Euler kernel

At each compact grid node the Euler time exponent is the actual Mellin
exponent shifted by the parity. A uniform bound on the squared time
allows the same Pi observation at every node and every refinement.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (powerF powerData power_regular powerExponentF powerExponentData decayF decayData)
open GaussianEulerSquareKernel (kernelF kernelData doubled)
open GaussianExponentialReference (recode_fixed)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaEulerHeadLower (translated translated_zero)
open GaussianNameArithmetic (multiplyF multiplyData multiply_at multiply_fast multiplyModulus recode_congr)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl cross_symm cross_trans)
open GaussianNamedInverseRate (independentRate rate_at rateNumerator rateDenominator denominator_positive)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (power power_zero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaGaussianFrozenDecay (frozenClock frozenNumerator frozenDenominator)
open TwistThetaGammaFrozenPiScale (numerator denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev phaseF : PR 2 := multiplyF constantF powerF
def phaseData (z E a b j : PTm n) : PTm n :=
  multiplyData constantF powerF (power (radiusPoint a b) j) (powerData z E a b)

private theorem power_data_congr (z w E B a b : PTm n)
    (h : Γ ⊢[PRAAx] ofGaussian z E ≐ ofGaussian w B) : Γ ⊢[PRAAx]
    powerData z E a b ≐ powerData w B a b := by
  have eq := GaussianEulerLogarithmicInputProperness.power_exponent_data_equal z w E B a b h
  unfold powerData GaussianEulerIntegrandName.powerRadius
  ipra_congr (GaussianRadiusExponentialName.data (GaussianNameBounds.U powerExponentF (var 0)) (var 0) : PTm 1)
    with [eq]

private theorem parity_phase (z E a b j : PTm n) (h : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z E a b)
    (hj : Γ ⊢[PRAAx] le j one) : Γ ⊢[PRAAx]
    crossEquivalent powerF phaseF (powerData (translated z E j) E a b) (phaseData z E a b j) := by
  let v := powerData z E a b
  let r := radiusPoint a b
  let m := power r j
  have regular := power_regular z E a b h
  ipra_cases (lt_or_eq_of_le hj) as [low, same] with [h, regular]
  · let Δ := lt j one :: Γ
    have zeroJ := le_antisymm (Order.le_of_lt_succ low) (zero_le j)
    have code : Δ ⊢[PRAAx] translated z E j ≐ translated z E zero := by
      ipra_congr (translated (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl z, .eqRefl E, zeroJ]
    have point := GaussianGammaFiniteValueProperness.fraction_equal (translated z E zero) z E h.andE₁
      (translated_zero z E)
    have move : Δ ⊢[PRAAx] ofGaussian (translated z E j) E ≐ ofGaussian (translated z E zero) E := by
      ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [code, .eqRefl E]
    have pm := power_data_congr (translated z E j) z E E a b (move.eqTrans point)
    have mono : Δ ⊢[PRAAx] m ≐ GaussianRationalSyntheticDivision.qone :=
      (congrAp2 GaussianRationalReciprocal.powerF zeroJ (.eqRefl r)).eqTrans (power_zero r)
    have bare := GaussianNamedGammaSineModulation.product_constant_one powerF v regular
    have commute := GaussianNameRingLaws.multiply_commutative constantF powerF
      m v (constant_regular m) regular
    have target : Δ ⊢[PRAAx] multiplyData powerF constantF v m ≐
        multiplyData powerF constantF v GaussianRationalSyntheticDivision.qone := by
      ipra_congr (multiplyData powerF constantF (var 0) (var 1) : PTm 2)
        with [.eqRefl v, mono]
    have fixed := cross_data_congr _ _ _ _ _ _ (.eqRefl _) target.eqSymm (cross_symm _ _ _ _ bare)
    exact cross_data_congr _ _ _ _ _ _ pm.eqSymm (.eqRefl _)
      (cross_trans _ _ _ _ _ _ fixed (cross_symm _ _ _ _ commute))
  · let Δ := (j ≐ one) :: Γ
    have c := GaussianEulerDecayFactorBounds.fraction_is_radius_point a b h.andE₂.andE₂
    have mono : Δ ⊢[PRAAx] m ≐ r :=
      (congrAp2 GaussianRationalReciprocal.powerF same (.eqRefl r)).eqTrans
        (power_one r (ofGaussian_canonical _ _ h.andE₂.andE₂))
    have e : Δ ⊢[PRAAx] translated z E one ≐ translated z E j := by
      ipra_congr (translated (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl z, .eqRefl E, same.eqSymm]
    have pe : Δ ⊢[PRAAx] powerData (translated z E one) E a b ≐ powerData (translated z E j) E a b := by
      ipra_congr (powerData (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [e, .eqRefl E, .eqRefl a, .eqRefl b]
    have md : Δ ⊢[PRAAx] GaussianEulerIntegrationByPartsParameterShift.powerProductData z E a b ≐
        phaseData z E a b j := by
      unfold GaussianEulerIntegrationByPartsParameterShift.powerProductData phaseData
      ipra_congr (multiplyData constantF powerF (var 0) (var 1) : PTm 2)
        with [c.eqTrans mono.eqSymm, .eqRefl (powerData z E a b)]
    exact cross_data_congr _ _ _ _ _ _ pe md
      (GaussianEulerIntegrationByPartsParameterShift.original_power_parameter_shift z E a b h)

abbrev cellF : PR 2 := multiplyF phaseF weightF
def cellData (z E a b j x : PTm n) : PTm n :=
  multiplyData phaseF weightF (phaseData z E a b j) (weightData a b x)

def phaseClock (p z E a b j : PTm n) : PTm n :=
  exponent (multiplyModulus constantF powerF (power (radiusPoint a b) j) (powerData z E a b)) p

def gaussianClock (p z E a b j x : PTm n) : PTm n :=
  exponent (multiplyModulus phaseF weightF (phaseData z E a b j) (weightData a b x)) p

/-- The original cell uses the literal phase and theta Gaussian observations at the computed product clocks. -/
theorem cell_at (p z E a b j x : PTm n) :
    let q := gaussianClock p z E a b j x
    Γ ⊢[PRAAx] ap2 cellF p (cellData z E a b j x) ≐
      qmul (ap2 powerF (phaseClock q z E a b j) (powerData z E a b))
        (TwistThetaGaussianParityVariation.sample a b j x q) := by
  intro q
  let t := phaseClock q z E a b j
  let h := power (radiusPoint a b) j
  let u := ap2 powerF t (powerData z E a b)
  let v := ap2 weightF q (weightData a b x)
  have phase := (multiply_at (Γ := Γ) constantF powerF h (powerData z E a b) q).eqTrans
    ((recode_congr (qmul_congr (constant_at t h) (.eqRefl u))).eqTrans (recode_fixed _ (qmul_canonical _ _)))
  have read := (multiply_at (Γ := Γ) phaseF weightF (phaseData z E a b j) (weightData a b x) p).eqTrans
    ((recode_congr (qmul_congr phase (.eqRefl v))).eqTrans (recode_fixed _ (qmul_canonical _ _)))
  exact read.eqTrans ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative h u) (.eqRefl v)).eqTrans
    (qmul_associative u h v))

/-- Compare the original cell and the quadratic Euler integrand at the same positive rational time. -/
theorem original_cell_rate (s k z E w B a b j W x : PTm n)
    (hz : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z E a b)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] le j one)
    (he : Γ ⊢[PRAAx] ofGaussian (doubled w B) B ≐ ofGaussian (translated z E j) E)
    (hW : Γ ⊢[PRAAx] le (a*a) (W*(b*b)))
    (hk : Γ ⊢[PRAAx] le (frozenClock s W x) k) : Γ ⊢[PRAAx]
    independentRate cellF kernelF (cellData z E a b j x)
      (kernelData (doubled w B) B a b (numerator k) (denominator k))
      (GaussianNameBounds.U phaseF (phaseData z E a b j)) (unit s) := by
  let m := power (radiusPoint a b) j
  let y := phaseData z E a b j
  let v := powerData (doubled w B) B a b
  let d := decayData (frozenNumerator k a) (frozenDenominator k b)
  let f := weightData a b x
  let t := GaussianNameBounds.U phaseF y
  have hy := multiply_fast constantF powerF m (powerData z E a b) (constant_regular m) (power_regular z E a b hz)
  have hd := GaussianEulerPositiveScalingIntegrand.decay_regular (Γ := Γ) (frozenNumerator k a) (frozenDenominator k b)
  have hf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN weightF f := by
    have signed := TwistThetaGaussianShiftIdentity.weight_signed a b x hz.andE₂.andE₂
    ipra_name_regular with [signed]
  have hv := power_regular (doubled w B) B a b (.andI hB hz.andE₂)
  have eq := cross_data_congr _ _ _ _ _ _
    (power_data_congr (doubled w B) (translated z E j) B E a b he).eqSymm (.eqRefl _)
    (parity_phase z E a b j hz hj)
  have same := GaussianNamedRateRadius.weaken phaseF phaseF y y zero one zero (unit s)
    (le_refl one) (unit_positive s) (le_of_eq_add (d := zero) (by ipra_ring))
    (GaussianNamedDifferenceRate.self_rate phaseF y hy)
  have weighted := GaussianEulerNamedPowerScalingPowerFrozen.multiply_same_denominator phaseF weightF phaseF decayF
    y f y d zero one (unit s) (GaussianNameBounds.U weightF f) t (unit_positive s)
    hy hf hy hd (GaussianNamedMultiplyRate.actual_name_bound weightF f hf)
    (GaussianNamedMultiplyRate.actual_name_bound phaseF y hy) same
    (TwistThetaGaussianFrozenDecay.original_decay_rate s k a b W x hz.andE₂.andE₂ hW hk)
  have paid := GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ t _ (by ipra_ring) (.eqRefl _) weighted
  have matched := GaussianGammaAdjacentCutoff.multiply_cross powerF phaseF decayF decayF v y d d hv hy hd hd eq (cross_refl _ _ hd)
  exact GaussianNamedRateTransport.transport cellF (multiplyF phaseF decayF) cellF kernelF _ _ _ _
    t (unit s) (unit_positive s) paid (cross_refl _ _ (multiply_fast phaseF weightF y f hy hf)) matched

/-- Read the rational Euler evaluator and the literal theta cell at independent clocks. -/
theorem original_cell_distance (s k p q z E w B a b j W x : PTm n)
    (hz : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z E a b)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] le j one)
    (he : Γ ⊢[PRAAx] ofGaussian (doubled w B) B ≐ ofGaussian (translated z E j) E)
    (hW : Γ ⊢[PRAAx] le (a*a) (W*(b*b)))
    (hk : Γ ⊢[PRAAx] le (frozenClock s W x) k) :
    let r := gaussianClock p z E a b j x
    let t := phaseClock r z E a b j
    let m := GaussianNameBounds.U phaseF (phaseData z E a b j)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 powerF t (powerData z E a b)) (TwistThetaGaussianParityVariation.sample a b j x r))
      (ap3 GaussianEulerQuadraticKernelCompactName.evaluatorF q (pairT a b)
        (GaussianEulerPositiveScalingIntegrand.fixedData w B (numerator k) (denominator k)))
      (rateNumerator m (unit s) p q) (rateDenominator (unit s) p q) := by
  intro r t m
  have out := rate_at cellF kernelF _ _ m (unit s) p q
    (original_cell_rate s k z E w B a b j W x hz hB hj he hW hk)
  have heuler := GaussianEulerQuadraticKernelCompactName.evaluator_at (Γ := Γ) q (pairT a b) w B
    (numerator k) (denominator k)
  have hr : Γ ⊢[PRAAx] kernelData (doubled w B) B (fstT (pairT a b)) (sndT (pairT a b))
      (numerator k) (denominator k) ≐ kernelData (doubled w B) B a b (numerator k) (denominator k) := by
    ipra_congr (kernelData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _, .eqRefl _, fst_pair a b, snd_pair a b, .eqRefl _, .eqRefl _]
  exact GaussianRationalDistanceOrder.distance_congr (cell_at p z E a b j x)
    ((heuler.eqTrans (congrAp2 kernelF (.eqRefl _) hr)).eqSymm) (.eqRefl _) (.eqRefl _) out

#print axioms cell_at
#print axioms original_cell_rate
#print axioms original_cell_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelCell
