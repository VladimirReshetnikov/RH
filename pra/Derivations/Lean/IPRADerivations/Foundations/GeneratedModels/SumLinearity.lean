import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.SumScale

/-! # Additivity of natural sums with independent parameters at a model point -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.PairedSum

theorem sum_add_model {M : PRAModel} {x : M.V} (A B C : PTm 2) (N y z w : PTm 1)
    (h : ∀ i, lt i N ∈ theory M x → (inst2 C i w ≐ inst2 A i y + inst2 B i z) ∈ theory M x) :
    (ap2 (sumF C) N w ≐ ap2 (sumF A) N y + ap2 (sumF B) N z) ∈ theory M x := by
  have s := sum_eq_model (M := M) (x := x) C (mixB A B) N w (pairT y z) (by
    intro i hi
    exact ipra_fact [e := h i hi] => e.eqTrans (mix_at A B i y z).eqSymm)
  exact ipra_fact [s] => s.eqTrans (sum_mix A B N y z)

#print axioms sum_add_model

end LeanProofs.IPRA.Foundations.GeneratedModels
