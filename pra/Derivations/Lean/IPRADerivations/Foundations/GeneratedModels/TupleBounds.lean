import IPRADerivations.Foundations.GeneratedModels.ProductPositive
import IPRADerivations.Foundations.TerminalLiftTuple

/-! # Bounding the number of tuples with varying radices

Pointwise bounds at every named position suffice, including for
a nonstandard number of positions. The empty product is allowed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple (small count count_le)
open ModelCompleteness (PRAModel)

theorem tuple_bounds {M : PRAModel} {x : M.V} (r : PTm 2) (v m S : PTm 1)
    (h : ∀ j, lt j m ∈ theory M x →
      le one (inst2 r j v) ∈ theory M x ∧ le (inst2 r j v) S ∈ theory M x) :
    small r v m S ∈ theory M x ∧ le one (count r v m) ∈ theory M x ∧
      le (count r v m) (pw S m) ∈ theory M x := by
  have cap : small r v m S ∈ theory M x :=
    (TermHull.bounded_iff M x (le (inst2 r (var 0) (Syn.shift v)) (Syn.shift S)) trivial m).mpr (by
      simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact fun j hj => (h j hj).2)
  exact ⟨cap,product_positive r m v (fun j hj => (h j hj).1),
    ipra_fact [cap] => count_le r v m S cap⟩

#print axioms tuple_bounds

end LeanProofs.IPRA.Foundations.GeneratedModels
