import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicFactor

/-! Extend the multiplication rule to the padded coefficient
list. Both neighboring slots then obey the same rule, including
at the implicit leading term. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def before (p d w i : PTm n) :=
  monus one (eqb i zero)*slot p d w (pred i)

ipra_subst before

variable {p d H w k i : PTm n}

theorem before_zero (p d w : PTm n) : Γ ⊢[PRAAx] before p d w zero ≐ zero := by
  unfold before
  ipra_rw [eqb_of_eq (.eqRefl zero),monus_self,zero_mul]

theorem before_next (p d w i : PTm n) : Γ ⊢[PRAAx] before p d w (succ i) ≐ slot p d w i := by
  have nz : Γ ⊢[PRAAx] neg (succ i ≐ zero) := .impI (succ_ne_zero' _ .hyp0)
  unfold before
  ipra_rw [eqb_of_ne nz,monus_zero,one_mul,pred_succ] using [subst_slot]

theorem before_lt (h : Γ ⊢[PRAAx] valid p d H) (w i : PTm n) :
    Γ ⊢[PRAAx] lt (before p d w i) (pw p d) := by
  ipra_cases (zero_or_succ i) as [z,s] with [h]
  · ipra_rw [z,before_zero] using [subst_before]
    exact zero_lt_pw (pos h) _
  · ipra_rw [s,before_next] using [subst_before]
    exact slot_lt h _ _

theorem outside (h : Γ ⊢[PRAAx] valid p d H)
    (hw : Γ ⊢[PRAAx] small p d k w) (hi : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] lower p d w i ≐ zero :=
  coef_high_zero (zero_lt_pw (pos h) d) hw hi

theorem slot_outside (h : Γ ⊢[PRAAx] valid p d H)
    (hw : Γ ⊢[PRAAx] small p d k w) (hi : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] slot p d w i ≐ zero := by
  have s := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  ipra_rw [s,next_slot] using [subst_slot]
  exact outside h hw (Order.le_of_lt_succ (lt_congr (.eqRefl _) s hi))

theorem adjoin_all (h : Γ ⊢[PRAAx] valid p d H) (a i : PTm n)
    (hw : Γ ⊢[PRAAx] small p d k w) :
    Γ ⊢[PRAAx] lower p d (adjoin p d H a k w) i ≐ combine p d H a (lower p d w i) (slot p d w i) := by
  ipra_cases (lt_or_le i (succ k)) as [inside,high] with [h,hw]
  · exact adjoin_at h _ _ inside
  · unfold combine
    ipra_rw [outside h (adjoin_small h a k w) high,outside h hw (le_of_lt high),
      slot_outside h hw high,right_zero h] using [subst_plus,subst_mul]
    exact (plus_zero h (zero_lt_pw (pos h) _)).eqSymm

theorem adjoin_slot (h : Γ ⊢[PRAAx] valid p d H) (a i : PTm n)
    (hw : Γ ⊢[PRAAx] small p d k w) :
    Γ ⊢[PRAAx] slot p d (adjoin p d H a k w) i ≐ combine p d H a (slot p d w i) (before p d w i) := by
  ipra_cases (zero_or_succ i) as [z,s] with [h,hw]
  · unfold combine
    ipra_rw [z,first_slot,first_slot,before_zero,right_zero h] using
      [subst_slot,subst_before,subst_plus,subst_mul]
    exact (plus_zero h (identity h).andE₁).eqSymm
  · ipra_rw [s,next_slot,next_slot,before_next] using [subst_slot,subst_before,subst_combine]
    exact adjoin_all h a _ hw

#print axioms before_lt
#print axioms slot_outside
#print axioms adjoin_all
#print axioms adjoin_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
