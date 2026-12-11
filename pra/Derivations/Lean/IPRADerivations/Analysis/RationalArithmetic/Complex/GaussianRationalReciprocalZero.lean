import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianProductNorm
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalFiberRightInverse
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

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
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalReciprocal (normNumerator inverseNumerator inverseDenominator reciprocal)
open GaussianRationalL1 (rawGaussian)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The reciprocal program returns the zero code at a point whose norm numerator is zero.** -/
theorem reciprocal_norm_zero (q : PTm n) (h0 : Γ ⊢[PRAAx] normNumerator q ≐ zero) :
    Γ ⊢[PRAAx] reciprocal q ≐ qzero := by
  have values := GaussianProductNorm.norm_zero_values (rawGaussian q) h0
  have _ : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (rawGaussian q) ComplexLogarithmRemainder.zeroCode :=
    GaussianRootAlgebra.equal_of_values
      (values.1.trans (GaussianRootAlgebra.re_zero (Γ := Γ)).symm)
      (values.2.trans (GaussianRootAlgebra.im_zero (Γ := Γ)).symm)
  have _ : Γ ⊢[PRAAx]
      GaussianRationalHorner.represents (reciprocal q) (inverseNumerator q) (inverseDenominator q) :=
    GaussianRationalHorner.ofGaussian_represents _ _ (zero_lt_succ _)
  ipra_gauss_eq using [inverseNumerator]

/-- **`u·(1 − u·q) = 0` for `u = reciprocal q`**, with no hypothesis on `q`. -/
theorem reciprocal_defect_zero (q : PTm n) :
    Γ ⊢[PRAAx] qmul (reciprocal q) (qadd qone (qmul (qnegative (reciprocal q)) q)) ≐ qzero := by
  refine .orE (zero_or_succ (normNumerator q)) ?_ ?_
  · have _ := reciprocal_norm_zero q (Prf.hyp0 (Γ := Γ))
    ipra_gauss_eq
  · have _ : ((normNumerator q ≐ succ (pred (normNumerator q))) :: Γ) ⊢[PRAAx]
        normNumerator q ≐ succ (pred (normNumerator q)) := Prf.hyp0
    have _ : ((normNumerator q ≐ succ (pred (normNumerator q))) :: Γ) ⊢[PRAAx]
        le one (normNumerator q) := by ipra_le!
    ipra_gauss_eq

#print axioms reciprocal_norm_zero
#print axioms reciprocal_defect_zero

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalZero
