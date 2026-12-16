import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Multiplication in the basis intertwines scalar extension

It suffices to test on tensors with a fixed last basis vector.
On these columns the identity is commutation with a regular scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockRank (reg_commute)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg_congr_matEq
  inRegAlg_regRep regRep_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h q u Q j : PTm n}

private theorem at_basis (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a q u h Q) (hj : Γ ⊢[PRAAx] lt j h) :
    let m := u*h
    let r := q*h
    let P := pick m h j
    Γ ⊢[PRAAx] matEq (matMul (matMul Q (evaluator E u h) r m (m*h)) P r (m*h) m)
      (matMul (extend (evaluator E q h) Q r r m h) P r (m*h) m) r m := by
  intro m r P
  let L := evaluator E q h
  have scalar := inRegAlg_congr_matEq (regRep_stdCol E h j hj) (inRegAlg_regRep E a h _ alg.andE₁)
  have comm := reg_commute alg scalar block
  have left := matEq_trans (matMul_assoc Q (evaluator E u h) P r m (m*h) m)
    (matMul_congr_right Q r m m (evaluator_pick E u hj))
  refine matEq_trans left (matEq_trans (matEq_symm comm) (matEq_symm ?_))
  refine matEq_trans (matMul_assoc L _ P r (r*h) (m*h) m)
    (matEq_trans (matMul_congr_right L r (r*h) m (pick_product Q r m h j)) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc L (pick r h j) Q r (r*h) r m))
    (matMul_congr_left Q r r m (evaluator_pick E q hj))

theorem evaluator_action (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a q u h Q) :
    Γ ⊢[PRAAx] matEq (matMul Q (evaluator E u h) (q*h) (u*h) ((u*h)*h))
      (extend (evaluator E q h) Q (q*h) (q*h) (u*h) h) (q*h) ((u*h)*h) := by
  apply of_picks
  unfold onPicks
  ipra_enter [hj] with [alg,block] using [subst_isCommRatAlg,subst_isBlockAlgMat,
    subst_matEq,subst_matMul,subst_evaluator,subst_extend,subst_pick]
  exact at_basis alg block hj

#print axioms evaluator_action

end LeanProofs.IPRA.Analysis.RationalSplitColumn
