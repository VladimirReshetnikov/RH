import IPRADerivations.Foundations.GeneratedModels.ClassListCover

/-! # The bounded search returns the unique matching representative -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.ClassList

open_ipra
open ModelCompleteness (PRAModel)

variable {C : ClassList} {M : PRAModel} {x : M.V} {P : PTm 1 → Prop} {i j v w : PTm 1}

theorem Cover.unique (h : C.Cover M x P) (a : P v)
    (hi : lt i C.size ∈ theory M x) (hj : lt j C.size ∈ theory M x)
    (r : C.Rel M x (read C.rep i) v) (s : C.Rel M x (read C.rep j) v) :
    (i ≐ j) ∈ theory M x := by
  have b := h.rep_valid hi
  have c := h.rep_valid hj
  have ij := h.trans b a c r (h.symm c a s)
  have ji := h.trans c a b s (h.symm b a r)
  rw [rep_at,rep_at] at ij ji
  exact FirstCover.entry_unique hi hj ((C.pairs_iff _ _).mpr ij) ((C.pairs_iff _ _).mpr ji)

/-- The input need not be an index or occur literally in the list. -/
theorem Cover.exact_label (h : C.Cover M x P) (a : P v) (hi : lt i C.size ∈ theory M x) :
    C.Rel M x (read C.rep i) v ↔ (read C.label v ≐ i) ∈ theory M x := by
  rw [label_at]
  unfold Rel FirstCover.Matches
  rw [← compareRow_at]
  apply FirstPreimage.inverse_exact C.compareRow hi
  intro j k hj hk u z
  rw [compareRow_at] at u z
  exact h.unique a hj hk u z

#print axioms Cover.unique
#print axioms Cover.exact_label

end LeanProofs.IPRA.Foundations.GeneratedModels.ClassList
