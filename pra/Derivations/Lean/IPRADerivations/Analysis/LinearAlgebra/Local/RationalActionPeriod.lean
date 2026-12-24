import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm

/-! # Changing the term for the period of a linear action -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicAction (subst_power)
open RationalMatrixAlgebra (subst_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n m : PTm 1}

theorem PeriodicAction.change_period (t : PeriodicAction M x p S n)
    (e : (n ≐ m) ∈ theory M x) : PeriodicAction M x p S m := by
  refine ⟨t.source,?_,t.integral,t.unit,t.action,?_⟩
  · exact ipra_fact [e,h := t.positive] => le_congr (.eqRefl one) e h
  · ipra_derive [e,h := t.period]
    ipra_rw [e] at h using [subst_matEq,subst_power]
    exact h

theorem PeriodicAction.succ_pred (t : PeriodicAction M x p S n) :
    (n ≐ succ (pred n)) ∈ theory M x :=
  ipra_fact [h := t.positive] => Common.pos_of_one_le h

#print axioms PeriodicAction.change_period
#print axioms PeriodicAction.succ_pred

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
