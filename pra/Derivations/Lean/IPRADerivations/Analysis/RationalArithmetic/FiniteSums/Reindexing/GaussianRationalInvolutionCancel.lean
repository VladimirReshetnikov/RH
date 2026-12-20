import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation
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
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (canonical qzero qadd)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (boundedRange inverseLaw mappedBody involution_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A canonical Gaussian rational code that is equal to its negative is the zero code. -/
theorem zero_of_self_negative (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x)
    (h : Γ ⊢[PRAAx] x ≐ qnegative x) : Γ ⊢[PRAAx] x ≐ qzero := by
  have doubled : Γ ⊢[PRAAx] qadd x x ≐ qzero :=
    (qadd_congr (.eqRefl x) h).eqTrans (GaussianCoefficientNormOrder.qsub_self x)
  exact GaussianProductCancellation.cancel_natural Common.one_le_two hx
    ((GaussianProductCancellation.twice_scalar x).eqTrans doubled)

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
