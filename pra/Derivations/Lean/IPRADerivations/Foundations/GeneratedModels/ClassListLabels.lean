import IPRADerivations.Foundations.GeneratedModels.ClassListLookup

/-! # Labels classify the entire domain covered by a finite list -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.ClassList

open_ipra
open ModelCompleteness (PRAModel)

variable {C : ClassList} {M : PRAModel} {x : M.V} {P : PTm 1 → Prop} {i j v w : PTm 1}

theorem Cover.into (h : C.Cover M x P) (a : P v) :
    lt (read C.label v) C.size ∈ theory M x := by
  obtain ⟨i,hi,r⟩ := h.covers a
  ipra_derive [hi,e := (h.exact_label a hi).mp r]
  exact lt_congr e.eqSymm (.eqRefl _) hi

theorem Cover.section_label (h : C.Cover M x P) (hi : lt i C.size ∈ theory M x) :
    (read C.label (read C.rep i) ≐ i) ∈ theory M x :=
  (h.exact_label (h.rep_valid hi) hi).mp (h.refl (h.rep_valid hi))

/-- Labels are a complete invariant on the covered domain. -/
theorem Cover.label_iff (h : C.Cover M x P) (a : P v) (b : P w) :
    (read C.label v ≐ read C.label w) ∈ theory M x ↔ C.Rel M x v w := by
  have hw := h.into b
  have z := h.rep_valid hw
  have r := (h.exact_label b hw).mpr (by
    ipra_derive []
    exact .eqRefl _)
  rw [← h.exact_label a hw]
  exact ⟨fun s => h.trans a z b (h.symm z a s) r,
    fun e => h.trans z b a r (h.symm a b e)⟩

#print axioms Cover.into
#print axioms Cover.section_label
#print axioms Cover.label_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.ClassList
