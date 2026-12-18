import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # Trace of a matrix with constant diagonal after weighting its columns

The sum of the weights replaces the ambient dimension. No sign
or integrality assumption on the weights is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans)
open RationalFiniteSum (sum_ext term termwiseEq)
open RationalMatrixAlgebra
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A U V N s : PTm n}

theorem trace_weighted (d : PTm n) (h : Γ ⊢[PRAAx] constantDiagonal A N s) :
    Γ ⊢[PRAAx] matTrace (matMul A (diagMat N d) N N N) N ≐
      multiply (matTrace (diagMat N d) N) s := by
  refine Prf.eqTrans ?_ ((sum_homogeneous diagSumBody N s (diagMat N d)).eqTrans
    (multiply_commutative _ _))
  refine sum_ext diagSumBody (scaledBody diagSumBody) _ _ _ ?_
  unfold termwiseEq
  ipra_enter [hi] using [subst_matMul,subst_diagMat]
  refine rationalEq_trans ?_ (rationalEq_symm (rationalEq_of_eq (scaled_term _ _ _ _)))
  rw [term,inst2_diagSumBody,term,inst2_diagSumBody]
  refine rationalEq_trans (matMul_diag_right _ _ _ _ _ _ hi hi) (rationalEq_of_eq ?_)
  exact (multiply_rationalEq_congr (h.allOpen.wk.impE hi) (rationalEq_refl _)).eqTrans
    (multiply_congr (.eqRefl _) (diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqSymm)

theorem trace_weighted_product (d : PTm n)
    (h : Γ ⊢[PRAAx] constantDiagonal (matMul U V N N N) N s) :
    Γ ⊢[PRAAx] matTrace (matMul U (matMul V (diagMat N d) N N N) N N N) N ≐
      multiply (matTrace (diagMat N d) N) s :=
  (matTrace_congr_matEq (matMul_assoc U V (diagMat N d) N N N N)).eqSymm.eqTrans
    (trace_weighted d h)

#print axioms trace_weighted
#print axioms trace_weighted_product

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
