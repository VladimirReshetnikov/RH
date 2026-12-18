import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBasisExtension
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularGroup

/-! # Coordinates on an independent family of initial columns

Apply the inverse of the completed basis. On the span of the original
columns this returns exactly their coefficients, with zero final digits.
Any selected block of rows therefore kills all preceding columns. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A i u j k : PTm n}

def coordinates (p N A i : PTm n) := reciprocal p N one (complete p N A i)

ipra_subst coordinates [subst_reciprocal,subst_complete]

theorem inverse_on_image {s l : PTm n} (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s A) (hl : Γ ⊢[PRAAx] lt l s)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] act p N (reciprocal p N s A) l (act p N A l u) ≐ u := by
  have e := left_inverse _ _ _ _ hf.andE₁ hf.andE₂.andE₁ ha.andE₁ ha.andE₂
  refine (composition _ _ _ _ _ _ _ hf.andE₁ hl).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_act]
  exact identity_action _ _ _ _ _ hf.andE₁ hl hu

theorem complete_belongs (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (h : Γ ⊢[PRAAx] independent p N A zero i) :
    Γ ⊢[PRAAx] belongs p N one (complete p N A i) := by
  have ok := complete_independent hf.andE₂.andE₂ hf.andE₂.andE₁ hi ha h
  refine .andI (matrix_lt _ hf.andE₁ hf.andE₂.andE₁) (permute_all _ _ _ _ hf.andE₁ ?_)
  unfold regular
  ipra_enter [hl] with [ok] using [subst_regularAt,subst_independent,subst_complete]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_regularAt]
  exact ok

theorem coordinates_belongs (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (h : Γ ⊢[PRAAx] independent p N A zero i) :
    Γ ⊢[PRAAx] belongs p N one (coordinates p N A i) :=
  inverse_belongs _ _ _ _ hf (complete_belongs hf hi ha h)

theorem coordinates_on_image (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (h : Γ ⊢[PRAAx] independent p N A zero i)
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] act p N (coordinates p N A i) zero (act p N A zero u) ≐ u :=
  (image_congr _ _ _ _ (complete_action hf.andE₁ hf.andE₂.andE₁ hi ha hu).eqSymm).eqTrans
    (inverse_on_image hf (complete_belongs hf hi ha h) (le_refl one)
      (lt_of_lt_of_le hu (pw_le_pw_exp (le_trans Common.one_le_two hf.andE₁) hi)))

theorem coordinates_column (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (h : Γ ⊢[PRAAx] independent p N A zero i)
    (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] act p N (coordinates p N A i) zero (column p N A zero j) ≐ unitVector p N j :=
  (image_congr _ _ _ _ (act_unit _ _ _ _ _ hf.andE₁ (lt_of_lt_of_le hj hi)).eqSymm).eqTrans
    (coordinates_on_image hf hi ha h (lt_of_lt_of_le (unit_short hf.andE₁ (lt_of_lt_of_le hj hi))
      (pw_le_pw_exp (le_trans Common.one_le_two hf.andE₁) hj)))

theorem coordinates_digit (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (h : Γ ⊢[PRAAx] independent p N A zero i)
    (hj : Γ ⊢[PRAAx] lt j i) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] digit p (act p N (coordinates p N A i) zero (column p N A zero j)) k ≐ eqb j k :=
  (coef_congr (.eqRefl _) (coordinates_column hf hi ha h hj) (.eqRefl _)).eqTrans
    (unit_digit _ _ _ _ hf.andE₁ hk)

theorem coordinates_cell (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (h : Γ ⊢[PRAAx] independent p N A zero i)
    (hj : Γ ⊢[PRAAx] lt j i) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell p N (product p N one (coordinates p N A i) A) zero k j ≐ eqb j k :=
  (column_digit _ _ _ _ _ _ hf.andE₁ hk).eqSymm.eqTrans ((coef_congr (.eqRefl _)
    (product_column _ _ _ _ _ _ _ hf.andE₁ (le_refl one) (lt_of_lt_of_le hj hi)) (.eqRefl _)).eqTrans
      (coordinates_digit hf hi ha h hj hk))

#print axioms coordinates_cell
#print axioms coordinates_belongs
#print axioms coordinates_on_image
#print axioms coordinates_digit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
