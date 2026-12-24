import IPRADerivations.Foundations.GeneratedModels.ClassList

/-! # Representatives for a relation on a covered domain -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.ClassList

open_ipra
open ModelCompleteness (PRAModel)

structure Cover (C : ClassList) (M : PRAModel) (x : M.V) (P : PTm 1 → Prop) : Prop where
  valid : ∀ {i}, lt i C.count ∈ theory M x → P (read C.rows i)
  complete : ∀ {v}, P v → ∃ i, lt i C.count ∈ theory M x ∧ C.Rel M x (read C.rows i) v
  refl : ∀ {v}, P v → C.Rel M x v v
  symm : ∀ {v w}, P v → P w → C.Rel M x v w → C.Rel M x w v
  trans : ∀ {u v w}, P u → P v → P w → C.Rel M x u v → C.Rel M x v w → C.Rel M x u w

variable {C : ClassList} {M : PRAModel} {x : M.V} {P : PTm 1 → Prop} {i v : PTm 1}

theorem pairs_iff (C : ClassList) (i j : PTm 1) :
    FirstCover.Matches M x C.pairs (var 0) i j ↔ C.Rel M x (read C.rows i) (read C.rows j) := by
  simp only [Rel,FirstCover.Matches,pairs_at]

theorem Cover.laws (h : C.Cover M x P) : FirstCover.Laws M x C.pairs C.count (var 0) := by
  constructor
  · intro i _ hi _ _
    exact (C.pairs_iff i i).mpr (h.refl (h.valid hi))
  · intro i j k hi hj hk a b
    exact (C.pairs_iff i k).mpr (h.trans (h.valid hi) (h.valid hj) (h.valid hk)
      ((C.pairs_iff i j).mp a) ((C.pairs_iff j k).mp b))

theorem Cover.rep_valid (h : C.Cover M x P) (hi : lt i C.size ∈ theory M x) :
    P (read C.rep i) := by
  rw [rep_at]
  exact h.valid (FirstCover.entry_spec hi).1

theorem Cover.covers (h : C.Cover M x P) (a : P v) :
    ∃ i, lt i C.size ∈ theory M x ∧ C.Rel M x (read C.rep i) v := by
  obtain ⟨j,hj,r⟩ := h.complete a
  have b := h.valid hj
  obtain ⟨hi,s⟩ := h.laws.code_spec hj ((C.pairs_iff j j).mpr (h.refl b))
  refine ⟨_,hi,h.trans (h.rep_valid hi) b a ?_ r⟩
  rw [rep_at]
  exact (C.pairs_iff _ j).mp s

#print axioms pairs_iff
#print axioms Cover.laws
#print axioms Cover.rep_valid
#print axioms Cover.covers

end LeanProofs.IPRA.Foundations.GeneratedModels.ClassList
