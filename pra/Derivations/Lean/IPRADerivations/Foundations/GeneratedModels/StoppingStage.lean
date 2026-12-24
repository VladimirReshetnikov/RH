import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Locating the stage at which a predicate stops holding

A condition P tested at stages t below s disappears between t and
t + 1 precisely when it holds and s is the successor of t. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.StoppingStage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {t s : PTm 1}

theorem stops_iff :
    (lt t s ∈ theory M x ∧ lt (succ t) s ∉ theory M x) ↔ (s ≐ succ t) ∈ theory M x := by
  constructor
  · rintro ⟨live,off⟩
    have upper : le s (succ t) ∈ theory M x := by
      have cases : (lt (succ t) s ⋎ le s (succ t)) ∈ theory M x := by
        ipra_derive []
        exact lt_or_le _ _
      exact (mem_or_iff.mp cases).resolve_left off
    exact ipra_fact [upper,live] => le_antisymm upper live
  · intro same
    refine ⟨?_,mem_neg_iff.mp ?_⟩
    · ipra_derive [same]
      exact le_congr (.eqRefl _) same.eqSymm (le_refl _)
    · ipra_derive [same]
      exact .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) same.wk Prf.hyp0))

theorem loss_iff {P : Prop} :
    ((lt t s ∈ theory M x ∧ P) ∧ ¬ (lt (succ t) s ∈ theory M x ∧ P)) ↔
      ((s ≐ succ t) ∈ theory M x ∧ P) := by
  constructor
  · rintro ⟨⟨earlier,hp⟩,later⟩
    exact ⟨stops_iff.mp ⟨earlier,fun h => later ⟨h,hp⟩⟩,hp⟩
  · rintro ⟨same,hp⟩
    obtain ⟨earlier,later⟩ := stops_iff.mpr same
    exact ⟨⟨earlier,hp⟩,fun h => later h.1⟩

#print axioms stops_iff
#print axioms loss_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.StoppingStage
