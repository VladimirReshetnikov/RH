import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Core.MultiSums

/-! # Digits of a single power of the radix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RuntimePermutationWords

open_ipra exports

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem power_digit_lt (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] lt j l) : Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  have positive := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hq) l)
  have step := Order.mul_lt_mul_left (pw_one_le (le_trans Common.one_le_two hq) j) hq
  have inc := lt_congr (Common.mul_one_right (pw q j)) (pw_succ q j).eqSymm step
  have quot := (Division.div_mod_of_lt positive
    (lt_of_lt_of_le inc (pw_le_pw_exp (le_trans Common.one_le_two hq) h))).andE₁
  exact ((congrAp2 remF quot (.eqRefl q)).eqTrans (rem_zero q)).eqTrans
    (eqb_zero_of_gt h).eqSymm

private theorem power_digit_eq (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] l ≐ j) : Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  have hq' := Common.pos_of_one_le (le_trans Common.one_le_two hq)
  have positive := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hq) l)
  have factor : Γ ⊢[PRAAx] pw q j ≐ pw q l * one :=
    (congrAp2 powF h.eqSymm (.eqRefl q)).eqTrans (by ipra_ring)
  have quot := Division.quo_eq_mul positive factor
  exact ((congrAp2 remF quot (.eqRefl q)).eqTrans (Division.div_mod_of_lt hq' hq).andE₂).eqTrans
    (eqb_of_eq h).eqSymm

private theorem power_digit_gt (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] lt l j) : Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  let d := monus j (succ l)
  have hq' := Common.pos_of_one_le (le_trans Common.one_le_two hq)
  have positive := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hq) l)
  have exponent : Γ ⊢[PRAAx] j ≐ l + succ d :=
    (eq_add_of_le h).eqTrans ((succ_add l d).eqTrans (add_succ l d).eqSymm)
  have quot := Division.quo_eq_mul positive
    ((congrAp2 powF exponent (.eqRefl q)).eqTrans (pw_add q l (succ d)))
  have split : Γ ⊢[PRAAx] pw q (succ d) ≐ zero + q * pw q d :=
    (pw_succ q d).eqTrans ((mul_comm (pw q d) q).eqTrans (zero_add _).eqSymm)
  have remains := (congrAp2 remF split (.eqRefl q)).eqTrans
    ((Division.div_mod_add_mul hq').andE₂.eqTrans (rem_zero q))
  exact ((congrAp2 remF quot (.eqRefl q)).eqTrans remains).eqTrans (eqb_zero_of_lt h).eqSymm

/-- Reduction of a single power has exactly its one nonzero digit
at that power's exponent in every base of at least two. -/
theorem power_digit (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  refine .orE (le_total l j) ?_ ?_
  · exact .orE (lt_or_eq_of_le Prf.hyp0)
      (power_digit_gt q j l hq.wk.wk Prf.hyp0)
      (power_digit_eq q j l hq.wk.wk Prf.hyp0)
  · exact .orE (lt_or_eq_of_le Prf.hyp0)
      (power_digit_lt q j l hq.wk.wk Prf.hyp0)
      (power_digit_eq q j l hq.wk.wk Prf.hyp0.eqSymm)

#print axioms power_digit

end LeanProofs.IPRA.Foundations.RuntimePermutationWords
