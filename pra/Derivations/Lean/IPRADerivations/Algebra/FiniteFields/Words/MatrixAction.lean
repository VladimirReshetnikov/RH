import IPRADerivations.Algebra.PolynomialWords.MonicPrefix
import IPRADerivations.Algebra.FiniteFields.Words.MultiplicationMatrix

/-! # A row multiplied by the regular matrix is the monic product

The induction compares each partial dot product with the product
of the scalar and a truncation of the input row. No primality or
irreducibility test is needed for the regular representation. -/

set_option autoImplicit false
set_option maxHeartbeats 960000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open HeckeColengthMonicWordMultiplication (reduced_word_product_lt reduced_word_product_assoc)
open LeanProofs.IPRA.Algebra.PolynomialWords (reduced_product_prefix_succ)
open WordField.Annihilator (trunc subst_trunc)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open PackedRectangle (entry subst_entry row subst_row row_digit row_lt factor factor_at mul_at
  fromRows_entry fromRows_at fromRows_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d H a i j k : PTm n}

theorem matrix_entry_of_pos (H a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d (multiplicationMatrix p d H a) i j ≐
      coef p (mul p d H a (xw p i)) j :=
  (fromRows_entry _ _ hp hi hj).eqTrans (coef_congr (.eqRefl _) (basisImage_at _ _ _ _ _) (.eqRefl _))

theorem matrix_row_of_bounds (a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d d (multiplicationMatrix p d H a) i ≐ mul p d H a (xw p i) := by
  have e := basisImage_at (Γ := Γ) p d H a i
  have b := reduced_word_product_lt p (width d) d H a (xw p i) hp hH (fits d)
  exact (fromRows_at _ (le_trans Common.one_le_two hp) hi (lt_congr e.eqSymm (.eqRefl _) b)).eqTrans e

private theorem monic_zero (a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) : Γ ⊢[PRAAx] mul p d H a zero ≐ zero := by
  have l := le_trans Common.one_le_two hp
  exact (rmod_congr_arg ((pmul_comm p (width d) a zero l).eqTrans (pmul_zero_left p _ a l))).eqTrans
    (rmod_low hp hH (fits d) (zero_lt_pw l d))

private def partialDot (p m d H A a i j k : PTm n) :=
  ap2 (sumF factor) k (pairT (pairT i j) (PackedRectangle.args p m d A (multiplicationMatrix p d H a)))

ipra_subst partialDot [PackedRectangle.subst_args,subst_multiplicationMatrix]

private theorem partialDot_succ (A H : PTm n) (l : Γ ⊢[PRAAx] le one p)
    (a : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] partialDot p m d H A a i j (succ k) ≐
      partialDot p m d H A a i j k + coef p (row p m d A i) k * coef p (mul p d H a (xw p k)) j :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ((factor_at _ _ _ _ _ _ _ _).eqTrans
    (congrMul (row_digit _ l hi hk).eqSymm (matrix_entry_of_pos _ _ l hk hj))))

private theorem partialDot_eq (A a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] rem (partialDot p m d H A a i j k) p ≐
      coef p (mul p d H a (trunc p (row p m d A i) k)) j := by
  have l := le_trans Common.one_le_two hp
  ipra_induct_upto k using [subst_partialDot,subst_coef,subst_mul,subst_trunc,subst_row]
  · unfold partialDot trunc
    ipra_rw [sum_zero,pw_zero,rem_one,monic_zero _ hp hH] using [subst_coef,subst_mul]
    exact (rem_zero_left l).eqTrans (coef_zero_word l _).eqSymm
  ipra_step [ih,hs] with [hp,hH,l,hi,hj,hk] using
    [subst_partialDot,subst_coef,subst_mul,subst_trunc,subst_row]
  have live := le_trans hs hk
  refine (congrAp2 remF (partialDot_succ _ _ l _ hi hj live) (.eqRefl _)).eqTrans ?_
  exact (rem_add_rems _ _ (Common.pos_of_one_le l)).eqTrans
    ((congrAp2 remF (congrAdd ih (.eqRefl _)) (.eqRefl _)).eqTrans
      (reduced_product_prefix_succ _ _ _ _ _ _ _ _ hp hH (fits _)
        (lt_of_lt_of_le live (fits _)) (lt_of_lt_of_le hj (fits _))).eqSymm)

theorem action_entry_of_bounds (A a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p m (PackedRectangle.mul p m d d A (multiplicationMatrix p d H a)) i j ≐
      coef p (mul p d H a (row p m d A i)) j := by
  have l := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] trunc p (row p m d A i) d ≐ row p m d A i :=
    (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le l d)) (row_lt _ _ _ _ l)).andE₂
  refine (mul_at _ _ _ l hi hj).eqTrans
    ((partialDot_eq _ _ hp hH hi hj (le_refl d)).eqTrans ?_)
  ipra_rw [e] using [subst_coef,subst_mul]

private theorem matrix_product_row {b : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] mul p d H b (row p d d (multiplicationMatrix p d H a) i) ≐
      mul p d H (mul p d H a b) (xw p i) := by
  have l := le_trans Common.one_le_two hp
  have u : Γ ⊢[PRAAx] mul p d H (mul p d H b a) (xw p i) ≐ mul p d H b (mul p d H a (xw p i)) :=
    reduced_word_product_assoc _ _ _ _ _ _ _ hp hH (wide _) hb ha
      (full_lt_width hp (zero_lt_pw l i) hi)
  have v : Γ ⊢[PRAAx] mul p d H b a ≐ mul p d H a b :=
    rmod_congr_arg (pmul_comm _ _ _ _ l)
  ipra_rw [matrix_row_of_bounds _ hp hH hi,u.eqSymm,v] using [subst_mul]

theorem matrix_product_of_bounds {b : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d d d (multiplicationMatrix p d H a) (multiplicationMatrix p d H b) ≐
      multiplicationMatrix p d H (mul p d H a b) := by
  have l := le_trans Common.one_le_two hp
  refine PackedRectangle.ext l (PackedRectangle.mul_lt _ _ _ _ _ l) (fromRows_lt _ _ _ _ l) ?_
  unfold PackedRectangle.agree PackedRectangle.sameColumn
  ipra_enter [hj,hi] with [hp,hH,l,ha,hb] using
    [subst_entry,PackedRectangle.subst_mul,subst_multiplicationMatrix,subst_mul]
  exact (action_entry_of_bounds _ _ hp hH hi hj).eqTrans
    ((coef_congr (.eqRefl _) (matrix_product_row hp hH ha hb hi) (.eqRefl _)).eqTrans
      (matrix_entry_of_pos _ _ l hi hj).eqSymm)

theorem action_entry (A : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (_ha : Γ ⊢[PRAAx] lt a (pw p d)) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p m (PackedRectangle.mul p m d d A (multiplicationMatrix p d H a)) i j ≐
      coef p (mul p d H a (row p m d A i)) j :=
  action_entry_of_bounds _ _ (base h) h.andE₂.andE₂.andE₁ hi hj

theorem matrix_product (h : Γ ⊢[PRAAx] valid p d H) {b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d d d (multiplicationMatrix p d H a) (multiplicationMatrix p d H b) ≐
      multiplicationMatrix p d H (mul p d H a b) :=
  matrix_product_of_bounds (base h) h.andE₂.andE₂.andE₁ ha hb

#print axioms action_entry_of_bounds
#print axioms matrix_product_of_bounds
#print axioms action_entry
#print axioms matrix_product

end LeanProofs.IPRA.Algebra.FiniteFields
