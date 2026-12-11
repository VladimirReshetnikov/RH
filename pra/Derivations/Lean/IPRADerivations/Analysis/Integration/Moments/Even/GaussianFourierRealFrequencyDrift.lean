import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentSolve
import IPRADerivations.Analysis.Integration.Quadrature.SquareSubstitution.GaussianRationalQuadratureSquareCells

/-! The two imaginary Fourier factors give the negative real Gaussian
frequency drift. On a sufficiently fine frequency step its multiplier
lies in the rational interval from zero to one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierRealFrequencyDrift

open_ipra
open ComplexLogarithmRemainder (oneCode scale eval_im_code eval_re_code)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianCompactRiemannName (fraction_congr)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierPhasePoint (point native)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalHorner
  (qadd qmul ofGaussian_canonical ofGaussian_represents qmul_canonical qmul_represents canonical_unique positive_product)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (bounded qnegative qnegative_canonical qnegative_represents qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureSquareCells (fraction_add_same)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_neg im_neg re_scale im_scale re_one im_one)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem imaginary_product (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (point false A B) (point false C D) ≐ decayPoint (A*C) (B*D) := by
  let x := axisNumerator A
  let y := axisNumerator C
  let u := ComplexLogarithmRemainder.neg (scale (A*C) oneCode)
  have pos := positive_product (Γ := Γ) B D hB hD
  have read := qmul_represents (Γ := Γ) (point false A B) (point false C D)
    x y B D hB hD (ofGaussian_represents x B hB) (ofGaussian_represents y D hD)
  have coordinates : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul x y) u := by
    apply equal_of_values <;>
      simp [x, y, u, axisNumerator, eval_im_code, eval_re_code, re_mul, im_mul, re_neg, im_neg, re_scale, im_scale,
        re_one, im_one]
  exact canonical_unique _ _ u (B*D) (qmul_canonical _ _) (qnegative_canonical _) pos
    (GaussianRationalHorner.represents_congr (.eqRefl _) coordinates (.eqRefl _) read)
    (qnegative_represents _ _ _ (ofGaussian_represents (scale (A*C) oneCode) (B*D) pos))

/-- Multiplying the imaginary first-moment factor by the imaginary
frequency increment gives exactly the real Gaussian drift coefficient. -/
theorem real_frequency_drift (k e b c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (point false e b) (qmul (fraction d (two*c)) (point false k b)) ≐
      decayPoint (d*e*k) ((two*c)*(b*b)) := by
  let scale := fraction d (two*c)
  let v := point false e b
  let w := point false k b
  let a := fraction (e*k) (b*b)
  have cpos := positive_product (Γ := Γ) two c Common.one_le_two hc
  have bpos := positive_product (Γ := Γ) b b hb hb
  have regroup : Γ ⊢[PRAAx] qmul v (qmul scale w) ≐ qmul (qmul v w) scale :=
    (qmul_congr (.eqRefl v) (qmul_commutative scale w)).eqTrans (qmul_associative v w scale).eqSymm
  have cancel : Γ ⊢[PRAAx] qmul a scale ≐ fraction (d*e*k) ((two*c)*(b*b)) :=
    (fraction_product (e*k) (b*b) d (two*c) bpos cpos).eqTrans
      (fraction_congr _ _ _ _ (by ipra_ring) (by ipra_ring))
  have low : Γ ⊢[PRAAx] qmul (decayPoint (e*k) (b*b)) scale ≐ decayPoint (d*e*k) ((two*c)*(b*b)) :=
    (qmul_congr (negative_as_minusOne a) (.eqRefl scale)).eqTrans
      ((qmul_associative minusOne a scale).eqTrans ((negative_as_minusOne (qmul a scale)).eqSymm.eqTrans
        (qnegative_congr cancel)))
  exact regroup.eqTrans ((qmul_congr (imaginary_product e b k b hb hb) (.eqRefl scale)).eqTrans low)

/-- The exact multiplier of the fine frequency recurrence has unit
modulus when the nonnegative drift numerator fits its denominator. -/
theorem multiplier_unit (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D) :
    Γ ⊢[PRAAx] bounded (qadd qone (decayPoint A D)) one one := by
  let B := monus D A
  have u : Γ ⊢[PRAAx] qadd (fraction A D) (fraction B D) ≐ qone :=
    (fraction_add_same A B D hD).eqTrans
      ((fraction_congr _ _ _ _ (eq_add_of_le hA).eqSymm (.eqRefl _)).eqTrans (fraction_one D hD))
  have e : Γ ⊢[PRAAx] qadd qone (decayPoint A D) ≐ fraction B D := by
    change Γ ⊢[PRAAx] qsub qone (fraction A D) ≐ fraction B D
    exact (qsub_congr u.eqSymm (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))
  have bound := radius_bounded (Γ := Γ) B D hD
  have exactRadius := bound_congr (fraction_is_radius_point B D hD).eqSymm (.eqRefl _) (.eqRefl _) bound
  have order := Common.monus_le_self (Γ := Γ) D A
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right B).eqSymm (one_mul D).eqSymm order) exactRadius)

#print axioms real_frequency_drift
#print axioms multiplier_unit

end LeanProofs.IPRA.Analysis.GaussianFourierRealFrequencyDrift
