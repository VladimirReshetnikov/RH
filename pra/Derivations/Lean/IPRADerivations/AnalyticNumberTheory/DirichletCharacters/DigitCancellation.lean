import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.DigitProduct

/-! Right cancellation for character digits in the range from one to the root order. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.CharacterDigits

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (rem_add_cancel_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem digit_positive (a : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) : Γ ⊢[PRAAx] le one a := by
  refine Order.lt_of_le_of_ne (zero_le a) (.impI ?_)
  exact succ_ne_zero (ha.wk.eqSymm.eqTrans (zero_bit (Prf.eqSymm Prf.hyp0)))

private theorem as_succ (a : PTm n) (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) :
    Γ ⊢[PRAAx] a ≐ succ (monus a one) :=
  (eq_add_of_le (digit_positive a ha)).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)

private theorem exponent_lt (m a : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] lt a (succ m)) : Γ ⊢[PRAAx] lt (monus a one) m := by
  have he := Order.le_of_lt_succ ha
  have b := Order.monus_le_of_le_add
    (le_congr (.eqRefl _) ((hm.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _)) he)
  exact lt_congr (.eqRefl _) hm.eqSymm (Order.lt_succ_of_le b)

/-- The literal digit product by a fixed nonzero unit digit is injective
on digits from one to the root order. The multiplier can have any positive code. -/
theorem digit_cancel_right (m a b c : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ra : Γ ⊢[PRAAx] lt a (succ m)) (rb : Γ ⊢[PRAAx] lt b (succ m))
    (ha : Γ ⊢[PRAAx] nonzeroT a ≐ one) (hb : Γ ⊢[PRAAx] nonzeroT b ≐ one)
    (hc : Γ ⊢[PRAAx] nonzeroT c ≐ one)
    (h : Γ ⊢[PRAAx] digitMulT m a c ≐ digitMulT m b c) : Γ ⊢[PRAAx] a ≐ b := by
  have h' := succ_inj ((digitMul_units m a c ha hc).eqSymm.eqTrans (h.eqTrans (digitMul_units m b c hb hc)))
  have cancel := rem_add_cancel_right hm (exponent_lt m a hm ra) (exponent_lt m b hm rb) h'
  exact (as_succ a ha).eqTrans ((congrSucc cancel).eqTrans (as_succ b hb).eqSymm)

#print axioms digit_cancel_right

end LeanProofs.IPRA.AnalyticNumberTheory.CharacterDigits

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitCancellation
export LeanProofs.IPRA.AnalyticNumberTheory.CharacterDigits (digit_cancel_right)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDigitCancellation
