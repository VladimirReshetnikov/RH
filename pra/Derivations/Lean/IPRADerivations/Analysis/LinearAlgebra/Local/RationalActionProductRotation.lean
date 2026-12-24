import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductStart

/-! # Cyclic rotation of a product under a periodic action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicAction (power power_succ subst_power)
open RationalMatrixAlgebra (matMul_id_left identityMat matMul_replace_left)
open RationalMatrixAlgebra
  (matEq matEq_symm matEq_trans matEq_of_eq matMul matMul_congr_right subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_algMul)

variable {M : PRAModel} {x : M.V} {E e S d z k : PTm 1} {A B C : PTm 2}

private theorem drop_first (comm : isCommRatAlg E e d ∈ theory M x)
    (unit : matEq (matMul S e d d one) e d one ∈ theory M x)
    (row : ∀ i, lt i k ∈ theory M x →
      matEq (inst2 B i z) (inst2 A (succ i) z) d one ∈ theory M x) :
    matEq (actionProduct B E (inst2 A zero z) S d z k)
      (actionProduct A E e S d z (succ k)) d one ∈ theory M x := by
  have first : matEq (inst2 A zero z) (actionProduct A E e S d z one) d one ∈ theory M x := by
    ipra_derive [comm,unit]
    ipra_rw [actionProduct_succ A E e S d z zero,actionProduct_zero A E e S d z]
      using [subst_matEq,subst_algMul,subst_matMul]
    ipra_alg_expr comm with [unit]
    rw [unit,_root_.mul_one]
  have h := actionProduct_block (B := B) (k := k) first (by
    intro i hi
    ipra_derive [e := row i hi]
    ipra_rw [(show _ ⊢[PRAAx] one + i ≐ succ i by ipra_ring)] using [subst_matEq,subst_inst2]
    exact e)
  ipra_derive [h]
  ipra_rw [(show _ ⊢[PRAAx] one + k ≐ succ k by ipra_ring)] at h using [subst_matEq,subst_actionProduct]
  exact h

/-- Rotating a full period by one row applies the action to its product.
For period one the row condition is empty. -/
theorem actionProduct_rotate (comm : isCommRatAlg E e d ∈ theory M x)
    (act : respects E S d ∈ theory M x)
    (unit : matEq (matMul S e d d one) e d one ∈ theory M x)
    (period : matEq (power S d (succ k)) (identityMat d) d d ∈ theory M x)
    (row : ∀ i, lt i k ∈ theory M x →
      matEq (inst2 B i z) (inst2 A (succ i) z) d one ∈ theory M x)
    (wrap : matEq (inst2 B k z) (inst2 A zero z) d one ∈ theory M x) :
    matEq (matMul S (actionProduct A E e S d z (succ k)) d d one)
      (actionProduct B E e S d z (succ k)) d one ∈ theory M x := by
  let X := inst2 A zero z
  let Y := actionProduct B E e S d z k
  ipra_derive [comm,act,period,wrap,h := drop_first comm unit row,
    init := actionProduct_start B X z k comm act]
  have step := matMul_congr_right S d d one (matEq_trans (matEq_symm h) init)
  have m := respects_at comm act Y (matMul (power S d k) X d d one)
  have last := matEq_trans (matMul_replace_left X one
    (matEq_trans (matEq_symm (matEq_of_eq (power_succ S d k))) period)) (matMul_id_left X d one)
  refine matEq_trans (matEq_trans step m) (matEq_trans ?_
    (matEq_symm (matEq_of_eq (actionProduct_succ B E e S d z k))))
  ipra_alg_expr comm with [last,wrap]
  rw [last,wrap,_root_.mul_comm]

#print axioms actionProduct_rotate

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
