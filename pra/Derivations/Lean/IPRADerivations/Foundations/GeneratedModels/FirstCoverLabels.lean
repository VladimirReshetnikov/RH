import IPRADerivations.Foundations.GeneratedModels.FirstCoverLength
import IPRADerivations.Foundations.GeneratedModels.FirstCoverStable

/-! # Recognizing first covers by labels on a finite prefix

The labeling program and its parameter may vary with the prefix. Only
active rows need labels, and every match must have two active endpoints. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)

structure Labels (M : PRAModel) (x : M.V) (R : PTm 3) (N y K : PTm 1)
    (active : PTm 1 → Prop) : Prop where
  valid : ∀ i j, lt i N ∈ theory M x → lt j N ∈ theory M x →
    Matches M x R y i j → active i ∧ active j
  labels : ∃ (F : PTm 2) (z : PTm 1), ∀ i j,
    lt i N ∈ theory M x → lt j N ∈ theory M x → active i → active j →
    lt (inst2 F i z) K ∈ theory M x ∧
      ((inst2 F i z ≐ inst2 F j z) ∈ theory M x ↔ Matches M x R y i j)

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N y K i j : PTm 1} {active : PTm 1 → Prop}

theorem Labels.self_iff (h : Labels M x R N y K active) (hi : lt i N ∈ theory M x) :
    Matches M x R y i i ↔ active i := by
  refine ⟨fun m => (h.valid i i hi hi m).1,fun a => ?_⟩
  obtain ⟨F,z,f⟩ := h.labels
  apply (f i i hi hi a a).2.mp
  ipra_derive []
  exact .eqRefl _

theorem Labels.laws (h : Labels M x R N y K active) : Laws M x R N y := by
  constructor
  · intro i j hi hj m
    exact (h.self_iff hi).mpr (h.valid i j hi hj m).1
  intro i j k hi hj hk ij jk
  obtain ⟨ai,aj⟩ := h.valid i j hi hj ij
  have ak := (h.valid j k hj hk jk).2
  obtain ⟨F,z,f⟩ := h.labels
  apply (f i k hi hk ai ak).2.mp
  ipra_derive [a := (f i j hi hj ai aj).2.mpr ij,b := (f j k hj hk aj ak).2.mpr jk]
  exact a.eqTrans b

theorem Labels.length_le (h : Labels M x R N y K active) :
    le (length R N y) K ∈ theory M x := by
  obtain ⟨F,z,f⟩ := h.labels
  refine length_le_of_labels F z ?_ ?_
  · intro i hi m
    have a := (h.self_iff hi).mp m
    exact (f i i hi hi a a).1
  intro i j hi hj mi mj
  exact (f i j hi hj ((h.self_iff hi).mp mi) ((h.self_iff hj).mp mj)).2.mp

theorem Labels.symm (h : Labels M x R N y K active) (hi : lt i N ∈ theory M x)
    (hj : lt j N ∈ theory M x) (m : Matches M x R y i j) : Matches M x R y j i := by
  obtain ⟨ai,aj⟩ := h.valid i j hi hj m
  obtain ⟨F,z,f⟩ := h.labels
  apply (f j i hj hi aj ai).2.mp
  exact ipra_fact [e := (f i j hi hj ai aj).2.mpr m] => e.eqSymm

theorem Labels.symmetricOnSelf (h : ∀ n, Labels M x R n y K active) :
    SymmetricOnSelf M x R y := by
  intro i j _ _ m
  refine (h (succ (i+j))).symm ?_ ?_ m
  · ipra_derive []
    exact Order.lt_succ_of_le (le_add_right _ _)
  · ipra_derive []
    exact Order.lt_succ_of_le (le_add_left _ _)

#print axioms Labels.self_iff
#print axioms Labels.laws
#print axioms Labels.length_le
#print axioms Labels.symm
#print axioms Labels.symmetricOnSelf

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
