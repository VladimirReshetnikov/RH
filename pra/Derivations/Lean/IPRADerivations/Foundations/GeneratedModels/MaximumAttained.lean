import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # A named index attaining a nonempty range maximum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open RangeMaximum (mx mx_le le_mx)

variable {M : PRAModel} {x : M.V}

theorem maximum_attained (f : PTm 2) (y : PTm 1) {N : PTm 1}
    (pos : le one N ∈ theory M x) :
    ∃ i, lt i N ∈ theory M x ∧ (inst2 f i y ≐ mx f N y) ∈ theory M x := by
  have first := ipra_fact [pos] => le_mx f (i := zero) (N := N) (x := y) pos
  rcases mem_or_iff.mp (ipra_fact [first] => lt_or_eq_of_le first) with lo | hit
  · have fail : Fm.all (lt (var 0) (Syn.shift N) ⟶
        le (inst2 f (var 0) (Syn.shift y)) (Syn.shift (pred (mx f N y)))) ∉ theory M x := by
      apply mem_neg_iff.mp
      ipra_derive [lo]
      have nz := le_trans (Common.one_le_succ _) lo
      exact .impI (le_lt_absurd _ (mx_le f Prf.hyp0) (Common.pred_lt_of_le nz.wk (le_refl _)))
    obtain ⟨i,hi,miss⟩ := (TermHull.counterexample_iff M x
      (le (inst2 f (var 0) (Syn.shift y)) (Syn.shift (pred (mx f N y)))) trivial N).mp fail
    simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at miss
    refine ⟨i,hi,?_⟩
    have upper := ipra_fact [hi] => le_mx f (x := y) hi
    exact (mem_or_iff.mp (ipra_fact [upper] => lt_or_eq_of_le upper)).resolve_left
      fun h => miss (ipra_fact [h] => Common.le_pred_of_lt h)
  · exact ⟨zero,pos,hit⟩

#print axioms maximum_attained

end LeanProofs.IPRA.Foundations.GeneratedModels
