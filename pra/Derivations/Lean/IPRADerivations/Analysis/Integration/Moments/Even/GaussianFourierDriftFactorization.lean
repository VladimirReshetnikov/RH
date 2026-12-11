import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerDampedTimeRate
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhasePoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! The Gaussian Fourier drift splits exactly into its zeroth and first
moments with their common rational panel width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierDriftFactorization

open_ipra
open ComplexLogarithmRemainder (oneCode scale eval_re_code eval_im_code)
open GaussianCompactRiemannName (fraction_congr)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierPhasePoint (point native)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qadd qmul ofGaussian ofGaussian_represents positive_product qmul_represents)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_neg im_neg re_scale im_scale re_one im_one)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point_scale (negative : Bool) (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (point negative A B) (fraction C D) ≐ point negative (A*C) (B*D) := by
  have parts := qmul_represents (Γ := Γ) (point negative A B) (fraction C D) (native negative A)
    (scale C oneCode) B D hB hD (ofGaussian_represents _ _ hB) (ofGaussian_represents _ _ hD)
  have aligned : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul (native negative A) (scale C oneCode))
      (native negative (A*C)) := by
    cases negative <;>
      apply equal_of_values <;>
      simp [native, axisNumerator, re_mul, im_mul, re_scale, im_scale, re_one, im_one,
        eval_re_code, eval_im_code]
  exact GaussianRationalHorner.canonical_unique _ _ _ _
    (GaussianRationalHorner.qmul_canonical _ _) (GaussianRationalHorner.ofGaussian_canonical _ _ (positive_product _ _ hB hD))
    (positive_product _ _ hB hD) (GaussianRationalHorner.represents_congr (.eqRefl _) aligned (.eqRefl _) parts)
    (ofGaussian_represents _ _ (positive_product _ _ hB hD))

private theorem decay_scale (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (decayPoint A B) (fraction C D) ≐ decayPoint (A*C) (B*D) := by
  let x := fraction A B
  let y := fraction C D
  unfold decayPoint
  exact (qmul_congr (negative_as_minusOne x) (.eqRefl y)).eqTrans
    ((qmul_associative _ _ _).eqTrans ((negative_as_minusOne (qmul x y)).eqSymm.eqTrans
      (qnegative_congr (fraction_product A B C D hB hD))))

/-- The native cell drift is the sum of a phase times a zeroth-moment
panel and a real Gaussian derivative times a first-moment panel. -/
theorem weighted_drift (negative : Bool) (W A B C k b c d : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) :
    let panel := fraction C B
    let time := fraction A B
    Γ ⊢[PRAAx] qmul W (qadd (decayPoint (two*c*A*C) (d*(B*B))) (point negative (k*C) (b*B))) ≐
      qadd (qmul (point negative k b) (qmul panel W))
        (qmul (decayPoint (two*c) d) (qmul panel (qmul time W))) := by
  intro panel time
  let v := point negative k b
  let α := decayPoint (two*c) d
  let L := decayPoint (two*c*A*C) (d*(B*B))
  let H := point negative (k*C) (b*B)
  have phase := point_scale negative k b C B hb hB
  have real : Γ ⊢[PRAAx] qmul (qmul α time) panel ≐ L := by
    have first := decay_scale (two*c) d A B hd hB
    have last := decay_scale (two*c*A) (d*B) C B (positive_product _ _ hd hB) hB
    have denom : Γ ⊢[PRAAx] (d*B)*B ≐ d*(B*B) := by ipra_ring
    exact (qmul_congr first (.eqRefl panel)).eqTrans (last.eqTrans
      (qnegative_congr (fraction_congr _ _ _ _ (.eqRefl _) denom)))
  have zeroMoment : Γ ⊢[PRAAx] qmul W H ≐ qmul v (qmul panel W) :=
    (qmul_commutative W H).eqTrans ((qmul_congr phase.eqSymm (.eqRefl W)).eqTrans (qmul_associative v panel W))
  have momentPanel : Γ ⊢[PRAAx] qmul time (qmul panel W) ≐ qmul panel (qmul time W) :=
    (qmul_associative time panel W).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative time panel) (.eqRefl W)).eqTrans (qmul_associative panel time W))
  have firstMoment : Γ ⊢[PRAAx] qmul W L ≐ qmul α (qmul panel (qmul time W)) :=
    (qmul_commutative W L).eqTrans ((qmul_congr real.eqSymm (.eqRefl W)).eqTrans
      ((qmul_associative (qmul α time) panel W).eqTrans
        ((qmul_associative α time (qmul panel W)).eqTrans (qmul_congr (.eqRefl α) momentPanel))))
  exact (qmul_add W L H).eqTrans ((qadd_congr firstMoment zeroMoment).eqTrans
    (GaussianReciprocalHorner.qadd_commutative _ _))

#print axioms weighted_drift

end LeanProofs.IPRA.Analysis.GaussianFourierDriftFactorization
