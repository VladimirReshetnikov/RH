import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarGridPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Trace pairings weighted by a regular element -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockRank (regular_comm)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg isStarAlg basisTraceGram
  inRegAlg subst_inRegAlg inRegAlg_regRep subst_algStar subst_regRep subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C L M W h : PTm n}

private theorem multiply_on_right {A B : PTm n}
    (pair : Γ ⊢[PRAAx] matEq (matMul L A h h h) (matMul B L h h h) h h)
    (comm : Γ ⊢[PRAAx] matEq (matMul W A h h h) (matMul A W h h h) h h) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L W h h h) A h h h)
      (matMul B (matMul L W h h h) h h h) h h := by
  refine matEq_trans (matMul_assoc L W A h h h h) (matEq_trans (matMul_congr_right L h h h comm) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc L A W h h h h))
    (matEq_trans (matMul_congr_left W h h h pair) (matMul_assoc B L W h h h h))

theorem pairsRegular_mul (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ok : Γ ⊢[PRAAx] pairsRegular E C L h) (reg : Γ ⊢[PRAAx] inRegAlg E a h W) :
    Γ ⊢[PRAAx] pairsRegular E C (matMul L W h h h) h := by
  unfold pairsRegular
  ipra_enter [hj] with [alg,ok,reg] using [subst_isCommRatAlg,subst_pairsRegular,subst_inRegAlg,
    subst_matEq,subst_matMul,subst_transpose,subst_regRep,subst_algStar,subst_stdCol]
  exact multiply_on_right (pairsRegular_at ok hj)
    (regular_comm alg reg (inRegAlg_regRep _ _ _ _ alg.andE₁))

theorem pairsRegular_congr (ok : Γ ⊢[PRAAx] pairsRegular E C L h)
    (eq : Γ ⊢[PRAAx] matEq L M h h) : Γ ⊢[PRAAx] pairsRegular E C M h := by
  unfold pairsRegular
  ipra_enter [hj] with [ok,eq] using [subst_pairsRegular,subst_matEq,subst_matMul,
    subst_transpose,subst_regRep,subst_algStar,subst_stdCol]
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm eq))
    (matEq_trans (pairsRegular_at ok hj) (matMul_congr_right _ _ _ _ eq))

theorem trace_pairing (alg : Γ ⊢[PRAAx] isStarAlg E a C h)
    (reg : Γ ⊢[PRAAx] inRegAlg E a h W)
    (eq : Γ ⊢[PRAAx] matEq L (matMul (basisTraceGram E C h) W h h h) h h) :
    Γ ⊢[PRAAx] pairsRegular E C L h :=
  pairsRegular_congr (pairsRegular_mul alg.andE₁ (trace_pairsRegular alg) reg) (matEq_symm eq)

#print axioms pairsRegular_mul
#print axioms pairsRegular_congr
#print axioms trace_pairing

end LeanProofs.IPRA.Analysis.RationalSplitColumn
