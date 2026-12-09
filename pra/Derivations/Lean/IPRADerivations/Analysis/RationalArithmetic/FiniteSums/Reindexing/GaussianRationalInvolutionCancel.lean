import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder

/-!
# A finite Gaussian rational sum with a sign-reversing involution is zero

Proved, for arbitrary terms in an arbitrary context:

* `zero_of_self_negative`: a canonical Gaussian rational code that is equal to its negative is the
  zero code;
* `involution_cancel`: if the index program `p` maps the indices below `N` into themselves, is its
  own inverse there, and the summand `Y` at `p i` is the negative of the summand at `i` for every
  `i < N`, then the sum of `Y` over the indices below `N` is zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiCancel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (oneCode)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (canonical canonical_unique ofGaussian ofGaussian_represents qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr naturalPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qone qone_canonical qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (boundedRange inverseLaw mappedBody involution_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "half" => ofGaussian oneCode two

private theorem double_self (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qadd x x ≐ natScale two x := by
  have read := natScale_congr (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ one + one) (.eqRefl x)
  have h := GaussianRationalNaturalScale.natScale_one_canonical x hx
  exact (read.eqTrans ((GaussianRationalNaturalScale.natScale_add one one x).eqTrans (qadd_congr h h))).eqSymm

private theorem half_double (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (half : PTm n) (natScale two x) ≐ x := by
  let a : PTm n := half
  let m : PTm n := naturalPoint two
  have ht : Γ ⊢[PRAAx] le one (two : PTm n) := zero_lt_succ one
  have hm : Γ ⊢[PRAAx] qmul m a ≐ qone :=
    canonical_unique _ _ _ two (GaussianRationalHorner.qmul_canonical _ _) qone_canonical ht
      (GaussianRationalHorner.represents_congr (natScale_as_product two a) (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
        (GaussianRationalNaturalScale.natScale_represents two a oneCode two ht (ofGaussian_represents oneCode two ht)))
      (GaussianRationalReciprocal.qone_represents_scaled two)
  exact (qmul_congr (.eqRefl a) (natScale_as_product two x)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative a m x).eqSymm.eqTrans
      ((qmul_congr ((GaussianRationalPowerAlgebra.qmul_commutative a m).eqTrans hm) (.eqRefl x)).eqTrans
        ((GaussianRationalFiniteProduct.raw_one_left x).eqTrans (GaussianTranslatedNonconstant.recode_eq x hx))))

/-- A canonical Gaussian rational code that is equal to its negative is the zero code. -/
theorem zero_of_self_negative (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x)
    (h : Γ ⊢[PRAAx] x ≐ qnegative x) : Γ ⊢[PRAAx] x ≐ qzero := by
  have doubled : Γ ⊢[PRAAx] qadd x x ≐ qzero :=
    (qadd_congr (.eqRefl x) h).eqTrans (GaussianCoefficientNormOrder.qsub_self x)
  exact (half_double x hx).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) ((double_self x hx).eqSymm.eqTrans doubled)).eqTrans (qmul_zero_right _))

/-- A finite sum whose summands are reversed in sign by an involution of the index range is
zero. -/
theorem involution_cancel (Y p : PTm 2) (N x : PTm n) (range : Γ ⊢[PRAAx] boundedRange p N x)
    (inverse : Γ ⊢[PRAAx] inverseLaw p p N x)
    (flip : Γ ⊢[PRAAx] termsEqual (mappedBody Y p) (negativeBody Y) N x x) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum Y N x ≐ qzero :=
  zero_of_self_negative _ (GaussianRationalFiniteSum.sum_canonical Y N x)
    ((involution_sum Y p N x range inverse).eqSymm.eqTrans
      ((GaussianRationalFiniteSum.sum_congr_bounded _ _ N x x flip).eqTrans (sum_negative Y N x)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiCancel
