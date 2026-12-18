import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionSlice

/-! # A common change of basis for all shears of a cyclic matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t i A B K J X : PTm n}

def cyclicLineBasis (p N A K J : PTm n) :=
  basisChange p N K J ⋏ fixesFirst p N K ⋏ companion p N (conjugate p N K J A)

ipra_subst cyclicLineBasis [subst_basisChange,subst_fixesFirst,subst_companion,subst_conjugate]

theorem sameHead_companion (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] sameHead p N A B) (b : Γ ⊢[PRAAx] companion p N B) :
    Γ ⊢[PRAAx] companion p N A := by
  unfold companion shiftRow
  ipra_enter [hi,hj] with [hp,h,b] using [subst_entry,subst_sameHead,subst_companion]
  exact (same_row_entry hp (le_of_lt hi) (le_of_lt hi) hj (sameHead_at h hi)).eqTrans
    (companion_at b hi hj)

private theorem shear_head (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (h : Γ ⊢[PRAAx] cyclicLineBasis p N A K J) :
    Γ ⊢[PRAAx] sameHead p N (mul p N N N (mul p N N N K A) (shear p N t X)) (mul p N N N K A) := by
  have g := first_inverse hp h.andE₂.andE₁ h.andE₁.andE₂.andE₂
  have b := h.andE₂.andE₂
  unfold sameHead
  ipra_enter [hi] with [hp,hn,g,b] using
    [subst_row,subst_mul,subst_shear,subst_companion,subst_fixesFirst,subst_conjugate]
  exact shear_product_row _ hp hn (le_of_lt hi)
    ((first_product _ hp g (le_of_lt hi)).eqSymm.eqTrans (companion_zero b hi))

theorem shear_companion (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (h : Γ ⊢[PRAAx] cyclicLineBasis p N A K J) :
    Γ ⊢[PRAAx] companion p N (conjugate p N K J (mul p N N N A (shear p N t X))) := by
  have u := le_trans Common.one_le_two hp
  unfold conjugate
  ipra_rw [(mul_assoc N N N N K A (shear p N t X) u).eqSymm] using [subst_companion,subst_mul]
  exact sameHead_companion u (sameHead_right _ u (shear_head _ hp hn h)) h.andE₂.andE₂

theorem shear_corner (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (h : Γ ⊢[PRAAx] cyclicLineBasis p N A K J) :
    Γ ⊢[PRAAx] corner p N (conjugate p N K J (mul p N N N A (shear p N t X))) ≐
      corner p N (conjugate p N K J A) := by
  have u := le_trans Common.one_le_two hp
  have g := first_inverse hp h.andE₂.andE₁ h.andE₁.andE₂.andE₂
  have r := Common.pred_lt (Common.pos_of_one_le (le_of_eq_add hn))
  refine (first_product _ hp g r).eqTrans (Prf.eqTrans ?_ (first_product _ hp g r).eqSymm)
  ipra_rw [(mul_assoc N N N N K A (shear p N t X) u).eqSymm] using [subst_entry]
  exact first_product _ hp (shear_first _ hp hn) r

theorem shear_slice_entry (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (h : Γ ⊢[PRAAx] cyclicLineBasis p N A K J) :
    Γ ⊢[PRAAx] inSlice p N (coefficient p N (conjugate p N K J A))
      (conjugate p N K J (mul p N N N A (shear p N t X))) :=
  .andI (conjugate_lt _ _ _ _ (le_trans Common.one_le_two hp)) (.andI (shear_companion _ hp hn h)
    (congrAp2 remF (congrMonus (.eqRefl _) (shear_corner _ hp hn h)) (.eqRefl _)))

#print axioms shear_slice_entry

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
