import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction
import IPRADerivations.Core.Chain

/-! # Uniqueness of a product along an action by bounded induction -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalOrthogonalBasis (matEqB)
open RationalMatrixAlgebra
  (matEq matEq_trans matEq_of_eq matMul matMul_congr_right subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (algMul regRep subst_algMul)

variable {M : PRAModel} {x : M.V} {E e S d z k : PTm 1} {A B C : PTm 2}

/-- Compare the product to any programmed sequence satisfying the same recursion
up to column equality. Each step may use facts known only for indices below k. -/
theorem actionProduct_unique (A : PTm 2) (E e S d z k : PTm 1) (W : PTm 1 → PTm 1)
    (body : PTm 2) (ev : ∀ i, Syn.subst (Syn.inst i) body = W i)
    (base : matEq e (W zero) d one ∈ theory M x)
    (step : ∀ i, lt i k ∈ theory M x →
      matEq (algMul E d (inst2 A i z) (matMul S (W i) d d one)) (W (succ i)) d one ∈
        theory M x) :
    matEq (actionProduct A E e S d z k) (W k) d one ∈ theory M x := by
  let a := actionProduct A (Syn.shift E) (Syn.shift e) (Syn.shift S) (Syn.shift d) (Syn.shift z) (var 0)
  have test : BoundedTest (matEq a body (Syn.shift d) one) :=
    ⟨matEqB a body (Syn.shift d) one,fun _ _ => Iff.rfl⟩
  refine bounded_induction (M := M) (x := x)
    (P := fun i => matEq (actionProduct A E e S d z i) (W i) d one ∈ theory M x)
    k test ?_ ?_ ?_
  · intro i
    simp only [a,subst_matEq,subst_actionProduct,Syn.subst_inst_shift,Syn.subst_var,
      Syn.inst_zero,InductTactics.subst_one,ev]
  · ipra_derive [base]
    exact matEq_trans (matEq_of_eq (actionProduct_zero A E e S d z)) base
  intro i hi ih
  ipra_derive [ih,h := step i hi]
  exact ipra_chain matEq_trans [
    matEq_of_eq (actionProduct_succ A E e S d z i),
    matMul_congr_right (regRep E d (inst2 A i z)) d d one (matMul_congr_right S d d one ih),h]

#print axioms actionProduct_unique

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
