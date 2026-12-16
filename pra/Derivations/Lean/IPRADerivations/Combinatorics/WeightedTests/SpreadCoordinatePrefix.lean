import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixForm

/-! # Leading coordinates of packed matrix pairings

A vector below q^k contributes zero in coordinates at or above k.
When both vectors have this bound, the matrix pairing only sees the
first k rows and columns of the same row reader. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k d x y : PTm n}

theorem digit_beyond (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k d)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) :
    Γ ⊢[PRAAx] digit q x d ≐ zero := by
  have h := Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le hq d))
    (lt_of_lt_of_le hx (pw_le_pw_exp hq hk))
  exact (congrAp2 remF h.andE₁ (.eqRefl q)).eqTrans (rem_zero q)

private theorem dot_pad (y m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) :
    Γ ⊢[PRAAx] dot q (k+m) x y ≐ dot q k x y := by
  ipra_induct m using [subst_dot]
  · ipra_rw [add_zero] using [subst_dot]
  · ipra_step [ih] with [hq,hx] using [subst_dot]
    unfold dot
    ipra_rw [add_succ,sum_succ',product_at,digit_beyond hq (le_add_right _ _) hx,
      zero_mul,add_zero] using [subst_digit]
    exact ih

theorem dot_prefix (y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k d) (hx : Γ ⊢[PRAAx] lt x (pw q k)) :
    Γ ⊢[PRAAx] dot q d x y ≐ dot q k x y :=
  (congrAp2 (sumF productDigit) (eq_add_of_le hk) (.eqRefl _)).eqTrans
    (dot_pad y _ hq hx)

theorem matrix_prefix (R : PTm 2) (z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k d) (hx : Γ ⊢[PRAAx] lt x (pw q k))
    (hy : Γ ⊢[PRAAx] lt y (pw q k)) :
    Γ ⊢[PRAAx] dot q d x (matVec R q d y z) ≐ dot q k x (matVec R q k y z) := by
  refine (dot_prefix _ hq hk hx).eqTrans ?_
  unfold dot
  apply sum_congr_bounded
  ipra_enter [hi] with [hq,hk,hy] using [subst_matVec]
  ipra_rw [product_at,product_at,matVec_at R _ _ hq (lt_of_lt_of_le hi hk),
    matVec_at R _ _ hq hi] using [subst_digit,subst_matVec]
  refine congrMul (.eqRefl _) (congrAp2 remF ?_ (.eqRefl _))
  exact (dot_comm _ _ _ _).eqTrans ((dot_prefix _ hq hk hy).eqTrans (dot_comm _ _ _ _))

#print axioms dot_prefix
#print axioms matrix_prefix

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
