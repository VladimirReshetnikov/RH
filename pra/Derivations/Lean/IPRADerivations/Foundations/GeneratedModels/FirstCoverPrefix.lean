import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.GeneratedModels.FirstCoverEnumeration

/-! # A cutoff for first covers

A retained address comes from the raw prefix exactly when its
position is below the number of entries retained in that prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FilteredEnumeration (rank_mono rank_lt_of_kept sel_spec)

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N J i y : PTm 1}

theorem length_mono (R : PTm 3) (y : PTm 1) (h : le J N ∈ theory M x) :
    le (length R J y) (length R N y) ∈ theory M x :=
  ipra_fact [h] => rank_mono (keep R) h y

theorem entry_lt_iff (hi : lt i (length R N y) ∈ theory M x) :
    lt (entry R N y i) J ∈ theory M x ↔ lt i (length R J y) ∈ theory M x := by
  have h := ipra_fact [hi] => sel_spec (keep R) hi
  constructor
  · intro low
    ipra_derive [h,low]
    exact lt_congr h.andE₂.andE₂ (.eqRefl _) (rank_lt_of_kept (keep R) h.andE₂.andE₁ low)
  · intro low
    ipra_derive [h,low]
    ipra_cases (lt_or_le (entry R N y i) J) as [yes,no] with [h,low]
    · exact yes
    · exact le_lt_absurd _ (le_congr (.eqRefl _) h.andE₂.andE₂ (rank_mono (keep R) no y)) low

#print axioms length_mono
#print axioms entry_lt_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
