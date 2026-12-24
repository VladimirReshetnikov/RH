import IPRADerivations.Foundations.BoundedLabelImage

/-! # One input per distinct output of a bounded program -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {L z i j r : PTm n}

def imageSize (F : PTm 2) (L z : PTm n) := size (joint F F) L z
def sample (F : PTm 2) (L z i : PTm n) := rep (joint F F) L z i

ipra_subst imageSize [subst_size]
ipra_subst sample [subst_rep]

theorem imageSize_pos (F : PTm 2) (z : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le one (imageSize F L z) :=
  joint_size_pos F F z hL

theorem sample_lt (hi : Γ ⊢[PRAAx] lt i (imageSize F L z)) :
    Γ ⊢[PRAAx] lt (sample F L z i) L :=
  (rep_spec (E := joint F F) hi).andE₁

theorem sample_injective (hi : Γ ⊢[PRAAx] lt i (imageSize F L z))
    (hj : Γ ⊢[PRAAx] lt j (imageSize F L z))
    (eq : Γ ⊢[PRAAx] inst2 F (sample F L z i) z ≐ inst2 F (sample F L z j) z) :
    Γ ⊢[PRAAx] i ≐ j := by
  have a := rep_spec (E := joint F F) hi
  have b := rep_spec (E := joint F F) hj
  have h := (joint_index_iff F F z a.andE₁ b.andE₁).iffMpr (.andI eq eq)
  exact a.andE₂.eqSymm.eqTrans (h.eqTrans b.andE₂)

theorem sample_cover (F : PTm 2) (z : PTm n) (hr : Γ ⊢[PRAAx] lt r L) :
    let i := index (joint F F) L z r
    Γ ⊢[PRAAx] lt i (imageSize F L z) ⋏ (inst2 F r z ≐ inst2 F (sample F L z i) z) := by
  have h := joint_row F F z hr
  exact .andI h.andE₁ h.andE₂.andE₁

#print axioms subst_imageSize
#print axioms subst_sample
#print axioms imageSize_pos
#print axioms sample_lt
#print axioms sample_injective
#print axioms sample_cover

end LeanProofs.IPRA.Foundations.BoundedClasses
