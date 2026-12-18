import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShear

/-! # The rows and column left unchanged by a shear -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t i j A B K L X : PTm n}

theorem first_product (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] fixesFirst p N B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry p N (mul p N N N A B) i zero ≐ entry p N A i zero := by
  have hn : Γ ⊢[PRAAx] le one N := le_trans (Common.one_le_succ _) hi
  have u := le_trans Common.one_le_two hp
  refine (mul_at _ _ _ u hi hn).eqTrans ((congrAp2 remF (Prf.eqTrans ?_ (dot_unit _ _ _ hp hn))
    (.eqRefl _)).eqTrans (rem_of_lt (Common.pos_of_one_le u) (entry_lt _ _ _ _ u)))
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,hn,h] using [subst_args,subst_unit,subst_fixesFirst]
  exact (factor_at _ _ _ _ _ _ _ _).eqTrans
    ((congrMul (.eqRefl _) ((fixesFirst_at h hk).eqTrans (unit_at hp hk hn).eqSymm)).eqTrans
      (factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem first_inverse (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] fixesFirst p N K) (a : Γ ⊢[PRAAx] mul p N N N L K ≐ unit p N) :
    Γ ⊢[PRAAx] fixesFirst p N L := by
  unfold fixesFirst
  ipra_enter [hi] with [hp,h,a] using [subst_entry,subst_fixesFirst,subst_mul,subst_unit]
  refine (first_product _ hp h hi).eqSymm.eqTrans ?_
  ipra_rw [a] using [subst_entry]
  exact unit_at hp hi (le_trans (Common.one_le_succ _) hi)

theorem shear_product (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (z : Γ ⊢[PRAAx] entry p N A i zero ≐ zero) :
    Γ ⊢[PRAAx] entry p N (mul p N N N A (shear p N t X)) i j ≐ entry p N A i j := by
  have u := le_trans Common.one_le_two hp
  refine (mul_at _ _ _ u hi hj).eqTrans ((congrAp2 remF (Prf.eqTrans ?_ (dot_unit _ _ _ hp hj))
    (.eqRefl _)).eqTrans (rem_of_lt (Common.pos_of_one_le u) (entry_lt _ _ _ _ u)))
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,hn,hj,z] using [subst_args,subst_unit,subst_shear,subst_entry]
  refine (factor_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _ _ _ _).eqSymm)
  ipra_cases (eq_or_ne (var 0) zero) as [e,ne] with [hp,hn,hj,z,hk]
  · ipra_rw [e] using [subst_entry]
    exact (mul_eq_zero_of_left z).eqTrans (mul_eq_zero_of_left z).eqSymm
  exact congrMul (.eqRefl _) (shear_below _ hp hn hk hj (OrderTactics.one_le_of_ne_zero ne))

theorem shear_product_row (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (hi : Γ ⊢[PRAAx] lt i N)
    (z : Γ ⊢[PRAAx] entry p N A i zero ≐ zero) :
    Γ ⊢[PRAAx] row p N N (mul p N N N A (shear p N t X)) i ≐ row p N N A i := by
  have u := le_trans Common.one_le_two hp
  refine ext u (column_size _ _ _ u) (column_size _ _ _ u) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,u,hn,hi,z] using [subst_row,subst_entry,subst_shear,subst_mul]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  exact (row_at _ u hi hj).eqTrans ((shear_product _ hp hn hi hj z).eqTrans (row_at _ u hi hj).eqSymm)

#print axioms first_inverse
#print axioms shear_product_row

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
