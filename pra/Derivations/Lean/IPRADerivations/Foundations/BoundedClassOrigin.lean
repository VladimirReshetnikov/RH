import IPRADerivations.Foundations.BoundedClassIndices

/-! # The first class of a nonempty bounded list

Zero is its own least representative, so its class has index zero
and the list of classes is nonempty. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open FilteredEnumeration (rank_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {N z : PTm n}

theorem least_zero (h : Γ ⊢[PRAAx] laws E N z) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] least E N z zero ≐ zero := by
  have hi : Γ ⊢[PRAAx] lt zero N := hn
  have hit := (trial_at E zero zero z).eqTrans (laws_at h hi).andE₁
  exact le_antisymm (Search.search_found hit hi).andE₂.andE₂ (zero_le _)

theorem index_zero (h : Γ ⊢[PRAAx] laws E N z) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] index E N z zero ≐ zero := by
  unfold index
  ipra_rw [least_zero h hn] using [FilteredEnumeration.rank,subst_ap2]
  exact rank_zero _ _

theorem rep_zero (h : Γ ⊢[PRAAx] laws E N z) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rep E N z zero ≐ zero := by
  have hi : Γ ⊢[PRAAx] lt zero N := hn
  have eq := (index_spec h hi).andE₁
  ipra_rw [index_zero h hn] at eq using [subst_rep]
  exact eq.eqTrans (least_zero h hn)

theorem size_pos (h : Γ ⊢[PRAAx] laws E N z) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (size E N z) := by
  have hi : Γ ⊢[PRAAx] lt zero N := hn
  exact lt_congr (index_zero h hn) (.eqRefl _) (index_spec h hi).andE₂

#print axioms least_zero
#print axioms index_zero
#print axioms rep_zero
#print axioms size_pos

end LeanProofs.IPRA.Foundations.BoundedClasses
