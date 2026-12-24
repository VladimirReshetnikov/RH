import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductRecurrence

/-! # Splitting a product along the action at a prescribed index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra
  (matEq matEq_symm matEq_trans matEq_of_eq matMul_congr_left subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (regRep_congr_matEq subst_algMul)

variable {M : PRAModel} {x : M.V} {E e S d z k : PTm 1} {A B C : PTm 2}

/-- A suffix can start from any column equal to the value at the cut. -/
theorem actionProduct_block {h u : PTm 1}
    (start : matEq u (actionProduct A E e S d z h) d one ∈ theory M x)
    (row : ∀ i, lt i k ∈ theory M x →
      matEq (inst2 B i z) (inst2 A (h + i) z) d one ∈ theory M x) :
    matEq (actionProduct B E u S d z k) (actionProduct A E e S d z (h + k)) d one ∈
      theory M x := by
  refine actionProduct_unique B E u S d z k (fun i => actionProduct A E e S d z (h + i))
    (actionProduct A (Syn.shift E) (Syn.shift e) (Syn.shift S) (Syn.shift d) (Syn.shift z)
      (Syn.shift h + var 0)) ?_ ?_ ?_
  · intro i
    simp only [subst_actionProduct,PTm.subst_add,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive [start]
    ipra_rw [add_zero h] using [subst_matEq,subst_actionProduct]
    exact start
  intro i hi
  ipra_derive [a := row i hi]
  ipra_rw [add_succ h i] using [subst_matEq,subst_actionProduct]
  exact matEq_trans (matMul_congr_left _ d d one (regRep_congr_matEq (E := E) a))
    (matEq_symm (matEq_of_eq (actionProduct_succ A E e S d z (h + i))))

#print axioms actionProduct_block

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
