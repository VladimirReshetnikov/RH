import IPRADerivations.Algebra.FiniteFields.Words.MultiplicationMatrix

/-! # A row multiplied by the regular matrix is the field product

The induction compares each partial dot product with the product
of the scalar and a truncation of the input row. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.Annihilator (trunc subst_trunc)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open PackedRectangle (entry subst_entry row subst_row row_digit row_lt factor factor_at mul_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d H a i j k : PTm n}

private def partialDot (p m d H A a i j k : PTm n) :=
  ap2 (sumF factor) k (pairT (pairT i j) (PackedRectangle.args p m d A (multiplicationMatrix p d H a)))

ipra_subst partialDot [PackedRectangle.subst_args,subst_multiplicationMatrix]

private theorem partialDot_succ (A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (a : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] partialDot p m d H A a i j (succ k) ≐
      partialDot p m d H A a i j k + coef p (row p m d A i) k * coef p (mul p d H a (xw p k)) j :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ((factor_at _ _ _ _ _ _ _ _).eqTrans
    (congrMul (row_digit _ (pos h) hi hk).eqSymm (matrix_entry _ h hk hj))))

private theorem partialDot_eq (A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] rem (partialDot p m d H A a i j k) p ≐
      coef p (mul p d H a (trunc p (row p m d A i) k)) j := by
  ipra_induct_upto k using [subst_partialDot,subst_coef,subst_mul,subst_trunc,subst_row]
  · unfold partialDot trunc
    ipra_rw [sum_zero,pw_zero,rem_one,right_zero h] using [subst_coef,subst_mul]
    exact (rem_zero_left (pos h)).eqTrans (coef_zero_word (pos h) _).eqSymm
  ipra_step [ih,hs] with [h,ha,hi,hj,hk] using
    [subst_partialDot,subst_coef,subst_mul,subst_trunc,subst_row,subst_valid]
  have l := le_trans hs hk
  refine (congrAp2 remF (partialDot_succ _ h _ hi hj l) (.eqRefl _)).eqTrans ?_
  exact (rem_add_rems _ _ (Common.pos_of_one_le (pos h))).eqTrans
    ((congrAp2 remF (congrAdd ih (.eqRefl _)) (.eqRefl _)).eqTrans
      (mul_trunc_next _ h ha l hj).eqSymm)

theorem action_entry (A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p m (PackedRectangle.mul p m d d A (multiplicationMatrix p d H a)) i j ≐
      coef p (mul p d H a (row p m d A i)) j := by
  have e : Γ ⊢[PRAAx] trunc p (row p m d A i) d ≐ row p m d A i :=
    (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le (pos h) d)) (row_lt _ _ _ _ (pos h))).andE₂
  refine (mul_at _ _ _ (pos h) hi hj).eqTrans
    ((partialDot_eq _ h ha hi hj (le_refl d)).eqTrans ?_)
  ipra_rw [e] using [subst_coef,subst_mul]

theorem matrix_product (h : Γ ⊢[PRAAx] valid p d H) {b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d d d (multiplicationMatrix p d H a) (multiplicationMatrix p d H b) ≐
      multiplicationMatrix p d H (mul p d H a b) := by
  refine PackedRectangle.ext (pos h) (PackedRectangle.mul_lt _ _ _ _ _ (pos h)) (matrix_lt _ h) ?_
  unfold PackedRectangle.agree PackedRectangle.sameColumn
  ipra_enter [hj,hi] with [h,ha,hb] using
    [subst_valid,subst_entry,PackedRectangle.subst_mul,subst_multiplicationMatrix,subst_mul]
  refine (action_entry _ h hb hi hj).eqTrans (Prf.eqTrans ?_ (matrix_entry _ h hi hj).eqSymm)
  ipra_rw [matrix_row _ h hi,(assoc h hb ha (monomial_lt h hi)).eqSymm] using [subst_coef,subst_mul]
  ipra_rw [comm h (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift a))] using [subst_coef,subst_mul]

#print axioms action_entry
#print axioms matrix_product

end LeanProofs.IPRA.Algebra.FiniteFields
