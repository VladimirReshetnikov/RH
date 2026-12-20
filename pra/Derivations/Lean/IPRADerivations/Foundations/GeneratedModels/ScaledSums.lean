import IPRADerivations.Core.ScaledSumOrder
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Compare natural sums from termwise inequalities at an arbitrary point.
Bounded search suffices even if the point does not generate the model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open TermHull (bounded_iff)

variable {M : PRAModel} {x : M.V}

theorem sum_le_model (A B : PTm 2) (L R N y t : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      le (L * inst2 A i y) (R * inst2 B i t) ∈ theory M x) :
    le (L * ap2 (sumF A) N y) (R * ap2 (sumF B) N t) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶ le
      (Syn.shift L * inst2 A (var 0) (Syn.shift y)) (Syn.shift R * inst2 B (var 0) (Syn.shift t)))
      ∈ theory M x := by
    refine (bounded_iff M x _ ?_ N).mpr ?_
    · exact le_QF _ _
    simp only [subst_le,PTm.subst_mul,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  exact of_derivation (ipra_uses [f]) (sum_scaled_le_scaled A B L R N y t Prf.hyp0)

#print axioms sum_le_model

end LeanProofs.IPRA.Foundations.GeneratedModels
