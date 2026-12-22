import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.CongruenceTactic

/-!
# Arithmetic of exponent digits for Dirichlet characters

Digit zero represents the zero character value. A positive digit `d`
represents the exponent `d - 1` modulo the root order `h`. Multiplication
therefore adds exponents modulo `h` when both inputs are nonzero.
If the order changes from `h` to `h * v`, multiply each exponent by `v`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.CharacterDigits

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_rems)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bit that tests whether a digit represents a nonzero character value. -/
def nonzeroT (a : PTm n) : PTm n := monus one (eqb a zero)

/-- Multiply exponent digits, preserving the zero code at a nonunit. -/
def digitMulT (h a b : PTm n) : PTm n :=
  nonzeroT a*nonzeroT b*(one+rem (monus a one+monus b one) h)

ipra_subst nonzeroT [subst_eqb]
ipra_subst digitMulT [subst_ap2]

theorem zero_bit {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] nonzeroT a ≐ zero :=
  Common.eqb_compl_zero_of_eq h

theorem successor_bit {a e : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ e) : Γ ⊢[PRAAx] nonzeroT a ≐ one :=
  Common.eqb_compl_one_of_ne (.impI (succ_ne_zero (h.wk.eqSymm.eqTrans Prf.hyp0)))

theorem zero_of_zero_bit {a : PTm n} (h : Γ ⊢[PRAAx] nonzeroT a ≐ zero) : Γ ⊢[PRAAx] a ≐ zero :=
  Common.eq_of_eqb_compl_zero h

theorem nonzeroT_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] nonzeroT a ≐ nonzeroT b :=
  congrMonus (.eqRefl _) (Common.congrEqb h (.eqRefl _))

theorem nonzeroT_of_pos {a : PTm n} (h : Γ ⊢[PRAAx] lt zero a) :
    Γ ⊢[PRAAx] nonzeroT a ≐ one :=
  (congrMonus (.eqRefl _) (eqb_zero_of_gt h)).eqTrans (monus_zero _)

theorem digitMul_congr (h : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] digitMulT h a b ≐ digitMulT h a' b' := by
  ipra_congr_app digitMulT [.eqRefl h, ha, hb]

theorem digitMul_zero_left (h a b : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ zero) :
    Γ ⊢[PRAAx] digitMulT h a b ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left ha)

theorem digitMul_zero_right (h a b : PTm n) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ zero) :
    Γ ⊢[PRAAx] digitMulT h a b ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_right hb)

/-- Evaluate the multiplication check for two nonzero digits. -/
theorem digitMul_units (h a b : PTm n)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] digitMulT h a b ≐ succ (rem (monus a one + monus b one) h) :=
  (mul_eq_of_left_one ((mul_eq_of_left_one ha).eqTrans hb)).eqTrans
    ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)

theorem digit_product_one (m : PTm n) : Γ ⊢[PRAAx] digitMulT m one one ≐ one :=
  (digitMul_units m one one (successor_bit (.eqRefl one)) (successor_bit (.eqRefl one))).eqTrans
    (congrSucc ((congrAp2 remF ((congrAdd (monus_self one) (monus_self one)).eqTrans (add_zero zero))
      (.eqRefl m)).eqTrans (rem_zero m)))

theorem digit_product_comm (m a b : PTm n) :
    Γ ⊢[PRAAx] digitMulT m a b ≐ digitMulT m b a :=
  congrMul (mul_comm _ _) (congrAdd (.eqRefl _) (congrAp2 remF (add_comm _ _) (.eqRefl _)))

theorem digit_product_zero_left (m a b : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ zero) :
    Γ ⊢[PRAAx] digitMulT m a b ≐ zero :=
  digitMul_zero_left m a b ha

theorem digit_product_congr (m : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] digitMulT m a b ≐ digitMulT m a' b' :=
  digitMul_congr m ha hb

theorem unit_product_bit (m a b : PTm n)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] nonzeroT (digitMulT m a b) ≐ one :=
  successor_bit (digitMul_units m a b ha hb)

theorem digit_product_bound (m a b : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] lt (digitMulT m a b) (succ m) := by
  have bits : Γ ⊢[PRAAx] le (nonzeroT a * nonzeroT b) one :=
    le_congr (.eqRefl _) (one_mul one)
      (Common.mul_le_mul (Common.monus_le_self _ _) (Common.monus_le_self _ _))
  refine lt_of_le_of_lt (mul_le_mul_right _ bits) ?_
  exact lt_congr ((one_mul _).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)).eqSymm
    (.eqRefl _) (Common.succ_le_succ (rem_lt' hm _))

private theorem decoded (m a b : PTm n)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] monus (digitMulT m a b) one ≐ rem (monus a one+monus b one) m :=
  (congrMonus (digitMul_units m a b ha hb) (.eqRefl one)).eqTrans
    ((succ_monus_succ _ zero).eqTrans (monus_zero _))

private theorem grouped (m a b c d : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one)
    (hc : Γ ⊢[PRAAx] nonzeroT c ≐ one) (hd : Γ ⊢[PRAAx] nonzeroT d ≐ one) :
    Γ ⊢[PRAAx] digitMulT m (digitMulT m a b) (digitMulT m c d) ≐
      succ (rem ((monus a one+monus b one)+(monus c one+monus d one)) m) :=
  (digitMul_units m _ _ (unit_product_bit m a b ha hb) (unit_product_bit m c d hc hd)).eqTrans
    (congrSucc ((congrAp2 remF (congrAdd (decoded m a b ha hb) (decoded m c d hc hd)) (.eqRefl m)).eqTrans
      (rem_add_rems (monus a one+monus b one) (monus c one+monus d one) hm).eqSymm))

/-- The unit digit of a product of two character laws is multiplicative. -/
theorem digit_product_interchange (m a b c d : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one)
    (hc : Γ ⊢[PRAAx] nonzeroT c ≐ one) (hd : Γ ⊢[PRAAx] nonzeroT d ≐ one) :
    Γ ⊢[PRAAx] digitMulT m (digitMulT m a b) (digitMulT m c d) ≐
      digitMulT m (digitMulT m a c) (digitMulT m b d) :=
  (grouped m a b c d hm ha hb hc hd).eqTrans
    ((congrSucc (congrAp2 remF (by ipra_ring) (.eqRefl m))).eqTrans
      (grouped m a c b d hm ha hc hb hd).eqSymm)

/-- Translate a nonzero digit through the ratio of the root orders. -/
abbrev scaleDigit (v a : PTm n) : PTm n := succ (monus a one * v)

private theorem monus_scaleDigit (v a : PTm n) :
    Γ ⊢[PRAAx] monus (scaleDigit v a) one ≐ monus a one * v :=
  (succ_monus_succ _ _).eqTrans (monus_zero _)

private theorem rem_scale (h H v x : PTm n) (hh : Γ ⊢[PRAAx] h ≐ succ (pred h))
    (hH : Γ ⊢[PRAAx] H ≐ succ (pred H)) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] H ≐ h * v) :
    Γ ⊢[PRAAx] rem (x * v) H ≐ rem x h * v := by
  have hd := div_mod_at (x := x) hh
  exact (div_mod_unique_at hH
    ((congrMul hd.andE₁ (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (h * quo x h + rem x h) * v ≐ (h * v) * quo x h + rem x h * v).eqTrans
        (congrAdd (congrMul he.eqSymm (.eqRefl _)) (.eqRefl _))))
    (lt_congr (.eqRefl _) he.eqSymm (Order.mul_lt_mul_right hv hd.andE₂))).andE₂

/-- Multiplication of nonzero digits commutes with changing the root order. -/
theorem digitMul_scale (h H v a b : PTm n)
    (hh : Γ ⊢[PRAAx] h ≐ succ (pred h)) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hv : Γ ⊢[PRAAx] le one v) (he : Γ ⊢[PRAAx] H ≐ h * v)
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one) :
    Γ ⊢[PRAAx] digitMulT H (scaleDigit v a) (scaleDigit v b) ≐ scaleDigit v (digitMulT h a b) :=
  (digitMul_units H _ _ (successor_bit (.eqRefl _)) (successor_bit (.eqRefl _))).eqTrans
    (congrSucc ((congrAp2 remF
      ((congrAdd (monus_scaleDigit v a) (monus_scaleDigit v b)).eqTrans (add_mul _ _ _).eqSymm)
      (.eqRefl _)).eqTrans
        ((rem_scale h H v _ hh hH hv he).eqTrans (congrMul (decoded h a b ha hb).eqSymm (.eqRefl v)))))

#print axioms digit_product_interchange
#print axioms digitMul_scale

end LeanProofs.IPRA.AnalyticNumberTheory.CharacterDigits

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitProduct
export LeanProofs.IPRA.AnalyticNumberTheory.CharacterDigits
  (zero_bit successor_bit zero_of_zero_bit digit_product_one digit_product_comm digit_product_zero_left
   subst_nonzeroT subst_digitMulT digit_product_congr unit_product_bit digit_product_bound digit_product_interchange)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitProduct
