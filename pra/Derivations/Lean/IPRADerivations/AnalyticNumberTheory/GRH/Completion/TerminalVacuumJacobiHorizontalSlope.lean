import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPhaseLinear
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTangent

/-! The exact rational phase increment along the horizontal axis is
the physical step times the Fourier slope. The same fraction
arithmetic cancels the step in a checked difference quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalSlope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerWeightedHalfDecay (radius_reciprocal)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhasePoint (point subst_point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalHorner (qmul qadd ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSummand (phaseOrder)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def phaseStep (N f u : PTm n) := num 8*N*f*u
def slope (negative : Bool) (h f : PTm n) := point negative (f*piNumerator h) (piDenominator h)

theorem small_phase_step (N f u : PTm n) (h : Γ ⊢[PRAAx] le (num 4*f*u) N) :
    Γ ⊢[PRAAx] le (num 8*phaseStep N f u) (phaseOrder N) := by
  unfold phaseStep phaseOrder
  ipra_le 16*𝔞 N*sl h

private theorem point_rescale (s : Bool) (a b k : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] point s (a*k) (b*k) ≐ point s a b :=
  (point_scale s a b k k hb hk).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (fraction_one k hk)).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ hb)))

/-- The literal imaginary increment is the horizontal step times
the native Fourier slope at the same pi snapshot. -/
theorem linear_argument (s : Bool) (h N f u : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] point s (angleNumerator h (phaseStep N f u)) (angleDenominator h (phaseOrder N)) ≐
      qmul (radiusPoint u N) (slope s h f) := by
  let k := num 16*N
  let a := f*piNumerator h
  let b := piDenominator h
  have hb := (pi_guard (Γ := Γ) h).andE₁
  have hk := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 16)) hN
  have ea : Γ ⊢[PRAAx] angleNumerator h (phaseStep N f u) ≐ (a*u)*k := by
    unfold angleNumerator phaseStep a k
    ipra_ring
  have eb : Γ ⊢[PRAAx] angleDenominator h (phaseOrder N) ≐ (b*N)*k := by
    unfold angleDenominator phaseOrder b k
    ipra_ring
  have stored : Γ ⊢[PRAAx] point s (angleNumerator h (phaseStep N f u)) (angleDenominator h (phaseOrder N)) ≐
      point s ((a*u)*k) ((b*N)*k) := by
    ipra_congr (point s (var 0) (var 1) : PTm 2) with [ea,eb] using [subst_point]
  have same := (point_scale s a b u N hb hN).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (fraction_is_radius_point u N hN)).eqTrans (qmul_commutative _ _))
  exact stored.eqTrans ((point_rescale s (a*u) (b*N) k (Common.one_le_mul _ _ hb hN) hk).eqTrans same)

/-- Cancel the positive horizontal increment in an actual rational
difference quotient. The original comparison error is multiplied by
the reciprocal step, without a rounded subtraction. -/
theorem quotient_bound (X Y L N u A B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hu : Γ ⊢[PRAAx] le one u) (hB : Γ ⊢[PRAAx] le one B)
    (lin : Γ ⊢[PRAAx] distanceBounded Y (qmul X (qadd qone (qmul (radiusPoint u N) L))) A B) :
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X)) (qmul X L) (N*A) (u*B) := by
  let v := radiusPoint u N
  let w := radiusPoint N u
  have inv : Γ ⊢[PRAAx] qmul w v ≐ qone :=
    radius_reciprocal u N hu hN
  have diff : Γ ⊢[PRAAx] distanceBounded (qsub Y X) (qmul X (qmul v L)) A B :=
    bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) lin
  have cancel : Γ ⊢[PRAAx] qmul w (qmul X (qmul v L)) ≐ qmul X L := by
    ipra_gauss_eq with [inv]
  exact distance_congr (.eqRefl _) cancel (.eqRefl _) (.eqRefl _)
    (distance_mul_left hu hB (radius_bounded N u hu) diff)

#print axioms linear_argument
#print axioms quotient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalSlope
