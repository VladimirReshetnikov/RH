import IPRADerivations.Core.LinearCombination
import IPRADerivations.Core.MultiSums
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # A constant difference along one column of two arrays -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open TermHull (bounded_induction BoundedTest)

theorem box_column_difference {M : PRAModel} {x : M.V} {A B : PTm 3} {i j z : PTm 1}
    (rel : ∀ r, lt r i ∈ theory M x →
      (inst3 A r j z + inst3 B (succ r) j z ≐ inst3 B r j z + inst3 A (succ r) j z) ∈ theory M x) :
    (inst3 A i j z + inst3 B zero j z ≐ inst3 B i j z + inst3 A zero j z) ∈ theory M x := by
  let φ := inst3 A (var 0) (Syn.shift j) (Syn.shift z) + Syn.shift (inst3 B zero j z) ≐
    inst3 B (var 0) (Syn.shift j) (Syn.shift z) + Syn.shift (inst3 A zero j z)
  refine bounded_induction (M := M) (x := x)
    (P := fun r => (inst3 A r j z + inst3 B zero j z ≐
      inst3 B r j z + inst3 A zero j z) ∈ theory M x)
    i (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro r
    simp only [φ,Fm.subst_eq,PTm.subst_add,subst_inst3,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
  · exact of_derivation .nil (add_comm _ _)
  · intro r hr ih
    ipra_derive [ih,edge := rel r hr]
    ipra_lc natEq ih - natEq edge

#print axioms box_column_difference

end LeanProofs.IPRA.Foundations.GeneratedModels
