import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # A constant factor in sums compared at a model point

The two bodies may use different parameters. A common factor in
all named summands pulls out of the bounded sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

theorem sum_scale_model {M : PRAModel} {x : M.V} (A B : PTm 2) (N y z K : PTm 1)
    (h : ∀ i, lt i N ∈ theory M x → (inst2 A i y ≐ K * inst2 B i z) ∈ theory M x) :
    (ap2 (sumF A) N y ≐ K * ap2 (sumF B) N z) ∈ theory M x := by
  have terms := TermHull.bounded M x
    (inst2 A (var 0) (Syn.shift y) ≐ Syn.shift K * inst2 B (var 0) (Syn.shift z)) trivial N (by
      simpa only [Fm.subst_eq, PTm.subst_mul, subst_inst2, Syn.subst_inst_shift,
        Syn.subst_var, Syn.inst_zero] using h)
  exact of_derivation (ipra_uses [terms]) (sum_scale_bounded A B N K z y Prf.hyp0)

#print axioms sum_scale_model

end LeanProofs.IPRA.Foundations.GeneratedModels
