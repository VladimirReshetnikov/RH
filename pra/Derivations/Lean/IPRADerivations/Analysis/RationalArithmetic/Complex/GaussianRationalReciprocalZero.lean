import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianProductNorm
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalFiberRightInverse
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-!
# The reciprocal program at a point of norm zero

`GaussianRationalReciprocal.reciprocal q` is the normalized code of
`den(q)·conj(num(q)) / succ (pred |num(q)|²)`; it is total, and `reciprocal_identity` gives
`q·reciprocal q = 1` when `|num(q)|² ≥ 1`.

## Results (arbitrary terms, arbitrary context)

* `reciprocal_norm_zero`: **`reciprocal q ≐ qzero` when the norm numerator of `q` is zero** (the
  numerator `den(q)·conj(num(q))` is then zero, and the canonical code of zero is unique);
* `reciprocal_defect_zero`: **`u·(1 − u·q) = 0` for `u = reciprocal q`, with no hypothesis on
  `q`**, in the form `qmul u (qadd qone (qmul (qnegative u) q)) ≐ qzero`: for a nonzero norm the
  second factor is zero, for a zero norm the first is.

No statement is made about `q` itself at a zero norm (`q` need not be the canonical zero code).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalZero

open_ipra
open GaussianRationalHorner (qzero qadd qmul canonical_unique represents_congr)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_left qmul_zero_right
  qzero_canonical)
open GaussianRationalReciprocal (normNumerator inverseNumerator inverseDenominator reciprocal
  reciprocal_canonical reciprocal_identity re_conjugate im_conjugate)
open GaussianRationalL1 (rawGaussian)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The reciprocal program returns the zero code at a point whose norm numerator is zero.** -/
theorem reciprocal_norm_zero (q : PTm n) (h0 : Γ ⊢[PRAAx] normNumerator q ≐ zero) :
    Γ ⊢[PRAAx] reciprocal q ≐ qzero := by
  have values := GaussianProductNorm.norm_zero_values (rawGaussian q) h0
  have same : Γ ⊢[PRAAx]
      GaussianRootAlgebra.equal (inverseNumerator q) ComplexLogarithmRemainder.zeroCode := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [inverseNumerator, GaussianRootAlgebra.re_scale, re_conjugate,
        GaussianRootAlgebra.re_zero, values.1]
      ring
    · simp only [inverseNumerator, GaussianRootAlgebra.im_scale, im_conjugate,
        GaussianRootAlgebra.im_zero, values.2]
      ring
  exact canonical_unique (reciprocal q) qzero ComplexLogarithmRemainder.zeroCode
    (inverseDenominator q) (reciprocal_canonical q) qzero_canonical (zero_lt_succ _)
    (represents_congr (.eqRefl _) same (.eqRefl _)
      (GaussianRationalHorner.ofGaussian_represents _ _ (zero_lt_succ _)))
    (GaussianRationalHorner.zero_represents _)

/-- **`u·(1 − u·q) = 0` for `u = reciprocal q`**, with no hypothesis on `q`. -/
theorem reciprocal_defect_zero (q : PTm n) :
    Γ ⊢[PRAAx] qmul (reciprocal q) (qadd qone (qmul (qnegative (reciprocal q)) q)) ≐ qzero := by
  refine .orE (zero_or_succ (normNumerator q)) ?_ ?_
  · exact (qmul_congr (reciprocal_norm_zero q Prf.hyp0) (.eqRefl _)).eqTrans (qmul_zero_left _)
  · have hN : ((normNumerator q ≐ succ (pred (normNumerator q))) :: Γ) ⊢[PRAAx]
        le one (normNumerator q) :=
      le_of_eq_add (d := pred (normNumerator q)) (Prf.hyp0.eqTrans (by ipra_ring))
    have inner : ((normNumerator q ≐ succ (pred (normNumerator q))) :: Γ) ⊢[PRAAx]
        qsub qone qone ≐ qzero := GaussianCoefficientNormOrder.qsub_self qone
    have product : ((normNumerator q ≐ succ (pred (normNumerator q))) :: Γ) ⊢[PRAAx]
        qmul (qnegative (reciprocal q)) q ≐ qnegative qone :=
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
        (GaussianRationalFiberRightInverse.multiply_negative_right q (reciprocal q))).eqTrans
        (RationalGaussianEmbedding.negative_congr (reciprocal_identity q hN))
    exact (qmul_congr (.eqRefl _) ((qadd_congr (.eqRefl qone) product).eqTrans inner)).eqTrans
      (qmul_zero_right _)

#print axioms reciprocal_norm_zero
#print axioms reciprocal_defect_zero

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalZero
