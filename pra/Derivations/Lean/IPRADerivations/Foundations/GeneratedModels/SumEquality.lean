import IPRADerivations.Core.SumLemmas
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Equal summands at every named index below a bound give equal natural sums
at any point of a PRA model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

theorem sum_eq_model {M : PRAModel} {x : M.V} (A B : PTm 2) (N y z : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → (inst2 A i y ≐ inst2 B i z) ∈ theory M x) :
    (ap2 (sumF A) N y ≐ ap2 (sumF B) N z) ∈ theory M x := by
  have terms := TermHull.bounded M x
    (inst2 A (var 0) (Syn.shift y) ≐ inst2 B (var 0) (Syn.shift z)) trivial N (by
      simpa only [Fm.subst_eq, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h)
  exact of_derivation (ipra_uses [terms]) (sum_congr_bounded A B y z N Prf.hyp0)

#print axioms sum_eq_model

end LeanProofs.IPRA.Foundations.GeneratedModels
