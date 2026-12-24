import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductRecurrence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Multiplicativity of products along a linear action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (algMul subst_algMul isCommRatAlg)

variable {M : PRAModel} {x : M.V} {E e S d z k : PTm 1} {A B C : PTm 2}

/-- A product of pointwise products factors, even if the action has no inverse. -/
theorem actionProduct_mul (comm : isCommRatAlg E e d ∈ theory M x) (act : respects E S d ∈ theory M x)
    (row : ∀ i, lt i k ∈ theory M x →
      matEq (inst2 C i z) (algMul E d (inst2 A i z) (inst2 B i z)) d one ∈ theory M x) :
    matEq (actionProduct C E e S d z k)
      (algMul E d (actionProduct A E e S d z k) (actionProduct B E e S d z k)) d one ∈
      theory M x := by
  let f (F : PTm 2) := actionProduct F (Syn.shift E) (Syn.shift e) (Syn.shift S)
    (Syn.shift d) (Syn.shift z) (var 0)
  refine actionProduct_unique C E e S d z k
    (fun i => algMul E d (actionProduct A E e S d z i) (actionProduct B E e S d z i))
    (algMul (Syn.shift E) (Syn.shift d) (f A) (f B)) ?_ ?_ ?_
  · intro i
    simp only [f,subst_algMul,subst_actionProduct,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive [comm]
    ipra_rw [actionProduct_zero A E e S d z,actionProduct_zero B E e S d z]
      using [subst_matEq,subst_algMul]
    ipra_alg_expr comm
  intro i hi
  ipra_derive [comm,act,h := row i hi]
  ipra_rw [actionProduct_succ A E e S d z i,actionProduct_succ B E e S d z i]
    using [subst_matEq,subst_algMul]
  have m := respects_at comm act (actionProduct A E e S d z i) (actionProduct B E e S d z i)
  ipra_alg_expr comm with [h,m]
  rw [h,m]
  ring

#print axioms actionProduct_mul

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
