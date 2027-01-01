import IPRADerivations.Foundations.GeneratedModels.FirstCoverFamily

/-! # Nonempty lists in a family of first covers

For size estimates one active index per list suffices. If the lists
are exhaustive, the index may also lie outside the common prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)

def Occupied (M : PRAModel) (x : M.V) (R : PTm 3) (N b y : PTm 1) :=
  ∀ t, lt t N ∈ theory M x → le one (length R b (pairT t y)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N b y K i : PTm 1}
  {active : PTm 1 → PTm 1 → Prop}

theorem LabeledFamily.occupied_of_prefix (h : LabeledFamily M x R N y K active)
    (hi : lt i b ∈ theory M x) (valid : ∀ t, lt t N ∈ theory M x → active t i) :
    Occupied M x R N b y := by
  intro t ht
  have hit := (h.self_iff ht).mpr (valid t ht)
  ipra_derive [low := ((h t ht b).laws.code_spec hi hit).1]
  exact lt_of_le_of_lt (zero_le _) low

theorem LabeledFamily.occupied_of_complete (h : LabeledFamily M x R N y K active)
    (complete : Simultaneous M x R N b y) (valid : ∀ t, lt t N ∈ theory M x → active t i) :
    Occupied M x R N b y := by
  intro t ht
  ipra_derive [low := (h.lookup complete ht (valid t ht)).1]
  exact lt_of_le_of_lt (zero_le _) low

#print axioms LabeledFamily.occupied_of_prefix
#print axioms LabeledFamily.occupied_of_complete

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
