import IPRADerivations.Core.Chain
import IPRADerivations.Core.SumSplit
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # Moving the first summand to the end at a model point

Identify a suffix by its named summands, then split off the first
summand to compare two cyclically shifted lists. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

theorem sum_suffix_model (A B : PTm 2) (n k y z : PTm 1)
    (h : ∀ i, lt i k ∈ theory M x → (inst2 B i z ≐ inst2 A (n+i) y) ∈ theory M x) :
    (ap2 (sumF A) (n+k) y ≐ ap2 (sumF A) n y + ap2 (sumF B) k z) ∈ theory M x := by
  have tail := sum_eq_model (M := M) (x := x) (offB A) B k (pairT n y) z (by
    intro i hi
    ipra_derive [row := h i hi]
    exact (inst2_offB_pair A i n y).eqTrans row.eqSymm)
  ipra_derive [tail]
  exact (sum_split A n k y).eqTrans (congrAdd (.eqRefl _) tail)

theorem sum_rotate_model (A B : PTm 2) (k y z : PTm 1)
    (h : ∀ i, lt i k ∈ theory M x → (inst2 B i z ≐ inst2 A (succ i) y) ∈ theory M x)
    (last : (inst2 B k z ≐ inst2 A zero y) ∈ theory M x) :
    (ap2 (sumF A) (succ k) y ≐ ap2 (sumF B) (succ k) z) ∈ theory M x := by
  have cut := sum_suffix_model (M := M) (x := x) A B one k y z (by
    intro i hi
    ipra_derive [row := h i hi]
    exact row.eqTrans (congrInst2 A ((succ_eq_add_one i).eqTrans (add_comm i one)) (.eqRefl y)))
  ipra_derive [cut,last]
  exact ipra_chain [
    congrAp2 (sumF A) ((succ_eq_add_one k).eqTrans (add_comm k one)) (.eqRefl y),
    cut, congrAdd (sum_singleton A y) (.eqRefl _), add_comm _ _,
    congrAdd (.eqRefl _) last.eqSymm, ← sum_succ' B k z]

#print axioms sum_suffix_model
#print axioms sum_rotate_model

end LeanProofs.IPRA.Foundations.GeneratedModels
