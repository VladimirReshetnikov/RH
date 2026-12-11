import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTimePhase
import IPRADerivations.Analysis.Euler.Integration.Parts.Recurrences.GaussianEulerIntegrationByPartsParameterShift
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Above time one, multiplying the checked unit phase by time approximates
an observation of the original Mellin power at the shifted parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierShift

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianEulerIntegrationByPartsParameterShift (powerProductF powerProductData original_power_parameter_shift)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors_same distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaRightPhase (rawPhase phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def internalClock (p w B a b : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus constantF powerF (fraction a b) (powerData w B a b)) p

private theorem multiplication_at (p w B a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ap2 powerProductF p (powerProductData w B a b) ≐
      qmul (radiusPoint a b) (rawPhase (internalClock p w B a b) w B a b) := by
  let k := internalClock p w B a b
  let x := powerData w B a b
  let t := fraction a b
  let q := ap2 constantF k t
  let r := rawPhase k w B a b
  have read := multiply_at (Γ := Γ) constantF powerF t x p
  have recode := GaussianNamedSmallPerturbationTransport.recode_fixed (Γ := Γ) (qmul q r) (qmul_canonical q r)
  have time := (constant_at (Γ := Γ) k t).eqTrans (GaussianEulerDecayFactorBounds.fraction_is_radius_point a b hb)
  exact (read.eqTrans recode).eqTrans (qmul_congr time (.eqRefl r))

/-- A common exterior phase clock suffices, even though the original name
for the shift multiplies its inputs at an internally later clock. -/
theorem shifted_power_observation (p w R B a b : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B a b)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) (above : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] distanceBounded (rawPhase p (shifted w B) B a b)
      (qmul (radiusPoint a b) (phase p w B a b)) (two*b+num 10*a) (b*unit p) := by
  let t := radiusPoint a b
  let s := rawPhase p (shifted w B) B a b
  let k := internalClock p w B a b
  let D := b*unit p
  have hb := hs.andE₂.andE₂
  have hP := unit_positive (Γ := Γ) p
  have hD := positive_product _ _ hb hP
  have phase := (TwistThetaStripTimePhase.phase_bounds p w R B a b hR hs (.orI₁ (.andI right above))).andE₂
  have changeName := GaussianNameEquivalence.cross_at powerF powerProductF (powerData (shifted w B) B a b)
    (powerProductData w B a b) p p (original_power_parameter_shift w B a b hs)
  have atLate := distance_congr (.eqRefl s) (multiplication_at p w B a b hb) (.eqRefl _) (.eqRefl _)
    (distance_two_errors_same hP changeName)
  have first : Γ ⊢[PRAAx] distanceBounded s (qmul t (rawPhase k w B a b)) (two*b) D := by
    ipra_radius_mono atLate
  have late : Γ ⊢[PRAAx] le p k := by unfold k internalClock GaussianFastValueCut.exponent; exact le_add_right _ _
  have retimed := GaussianNameEquivalence.point_at_later powerF (powerData w B a b) p k (power_regular w B a b hs) late
  have time := radius_bounded a b hb
  have clockChange := distance_mul_left hb hP time retimed
  have contract := distance_mul_left hb hP time phase
  have restored := distance_triangle_same _ _ _ _ _ D hD clockChange contract
  have total := distance_triangle_same _ _ _ _ _ D hD first restored
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) total

#print axioms shifted_power_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierShift
