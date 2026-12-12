import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicValue
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicCommute

/-! Evaluate after adjoining X+a. The value through the next
coefficient is the sum of the next prefix value and a times
the current prefix value of the original word. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a x k w : PTm n}

private theorem rectangle (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (b c e : PTm n) {z : PTm n} (hz : Γ ⊢[PRAAx] lt z (pw p d)) :
    Γ ⊢[PRAAx] combine p d H x (combine p d H a b c) (combine p d H a e z) ≐
      combine p d H a (combine p d H x b e) (combine p d H x c z) := by
  unfold combine
  ipra_rw [distribute h x,distribute h a,interchange h hx ha hz] using [subst_plus,subst_mul]
  exact exchange h _ _ _ _

private theorem at_one (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) :
    Γ ⊢[PRAAx] combine p d H x one zero ≐ one :=
  (congr_plus p d (.eqRefl _) (right_zero h _)).eqTrans (plus_zero h (identity h).andE₁)

theorem prefix_adjoin (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hw : Γ ⊢[PRAAx] small p d k w) (i : PTm n) :
    Γ ⊢[PRAAx] value p d H (adjoin p d H a k w) x (succ i) ≐
      combine p d H a (value p d H w x (succ i)) (value p d H w x i) := by
  ipra_induct i using [subst_value,subst_adjoin,subst_combine]
  · refine (append _ _ _ _ _ _).eqTrans ?_
    ipra_rw [adjoin_all h a zero hw,first_slot,append,init,init] using [subst_combine]
    have r := triple h hx ha (lower p d w zero) one (zero_lt_pw (pos h) d)
    ipra_rw [at_one h a,at_one h x] at r using [subst_combine]
    exact r
  · ipra_step [ih] with [h,hx,ha,hw] using
      [subst_valid,subst_small,subst_value,subst_adjoin,subst_combine]
    refine (append _ _ _ _ _ _).eqTrans ?_
    ipra_rw [ih,adjoin_all h _ _ hw,next_slot] using [subst_combine]
    refine (rectangle h hx ha _ _ _ (value_lt h _ _ _)).eqTrans ?_
    exact congr_plus _ _ (append _ _ _ _ _ _).eqSymm
      (mul_congr_right _ _ _ _ (append _ _ _ _ _ _).eqSymm)

#print axioms prefix_adjoin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
