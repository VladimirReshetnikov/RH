import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductRecurrence

/-! # Changing factors up to column equality and recovering the orbit product -/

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

theorem actionProduct_congr {y : PTm 1} (E e S : PTm 1)
    (row : ∀ i, lt i k ∈ theory M x → matEq (inst2 A i z) (inst2 B i y) d one ∈ theory M x) :
    matEq (actionProduct A E e S d z k) (actionProduct B E e S d y k) d one ∈ theory M x := by
  refine actionProduct_unique A E e S d z k (actionProduct B E e S d y)
    (actionProduct B (Syn.shift E) (Syn.shift e) (Syn.shift S) (Syn.shift d) (Syn.shift y) (var 0))
    ?_ ?_ ?_
  · intro i
    simp only [subst_actionProduct,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive []
    exact matEq_symm (matEq_of_eq (actionProduct_zero B E e S d y))
  intro i hi
  ipra_derive [h := row i hi]
  exact matEq_trans (matMul_congr_left _ d d one (regRep_congr_matEq (E := E) h))
    (matEq_symm (matEq_of_eq (actionProduct_succ B E e S d y i)))

theorem actionProduct_constant {v : PTm 1} (E e S : PTm 1)
    (row : ∀ i, lt i k ∈ theory M x → matEq (inst2 A i z) v d one ∈ theory M x) :
    matEq (actionProduct A E e S d z k) (orbitProduct E e S d v k) d one ∈ theory M x := by
  refine actionProduct_unique A E e S d z k (orbitProduct E e S d v)
    (orbitProduct (Syn.shift E) (Syn.shift e) (Syn.shift S) (Syn.shift d) (Syn.shift v) (var 0))
    ?_ ?_ ?_
  · intro i
    simp only [subst_orbitProduct,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive []
    exact matEq_symm (orbitProduct_zero E e S d v)
  intro i hi
  ipra_derive [h := row i hi]
  exact matEq_trans (matMul_congr_left _ d d one (regRep_congr_matEq (E := E) h))
    (matEq_symm (orbitProduct_succ E e S d v i))

#print axioms actionProduct_congr
#print axioms actionProduct_constant

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
