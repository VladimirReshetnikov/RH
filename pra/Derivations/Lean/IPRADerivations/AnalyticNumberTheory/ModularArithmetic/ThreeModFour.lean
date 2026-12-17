import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPower
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.Core.ParityArith
import IPRADerivations.Foundations.NumeralPrimes

/-! # Numbers congruent to three modulo four

`three_mod_four`: if `p ≡ 3` modulo 4, then `p` is odd, `p > 2`, and
`⌊p/2⌋ = (p−1)/2` is odd. These are the three conditions on the prime in
`septic_inert_three_mod_four` and in `septic_fourth_root`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A number congruent to three modulo four is odd, exceeds two, and has an odd half. -/
theorem three_mod_four (p : PTm n) (h : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3) :
    Γ ⊢[PRAAx] rem p two ≐ one ⋏ lt two p ⋏ par (half p) ≐ one := by
  let k := quo p (num 4)
  have four_pos : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ succ (pred (num 4)) :=
    Common.pos_of_one_le (num_le (a := 1) (b := 4) (by decide))
  have e : Γ ⊢[PRAAx] p ≐ num 4 * k + num 3 :=
    (div_mod_at (x := p) four_pos).andE₁.eqTrans (congrAdd (.eqRefl _) h)
  have e2 : Γ ⊢[PRAAx] p ≐ two * (two * k + one) + one :=
    e.eqTrans (by ipra_ring : Γ ⊢[PRAAx] num 4 * k + num 3 ≐ two * (two * k + one) + one)
  have two1 : Γ ⊢[PRAAx] lt (one : PTm n) two := le_refl two
  have odd : Γ ⊢[PRAAx] rem p two ≐ one :=
    Multiplicative.rem_eq' (Common.two_pos (Γ := Γ)) e2 two1
  have big : Γ ⊢[PRAAx] lt two p :=
    le_congr (.eqRefl _)
      (e.eqTrans (by ipra_ring : Γ ⊢[PRAAx] num 4 * k + num 3 ≐ num 3 + num 4 * k)).eqSymm
      (le_add_right (num 3) (num 4 * k))
  have o := odd_of (par_of_rem_two p odd)
  have s : Γ ⊢[PRAAx] succ (two * half p) ≐ succ (two * (two * k + one)) :=
    (succ_eq_add_one _).eqTrans (o.eqSymm.eqTrans (e2.eqTrans (succ_eq_add_one _).eqSymm))
  have c : Γ ⊢[PRAAx] two * half p ≐ two * (two * k + one) :=
    (pred_succ _).eqSymm.eqTrans ((congrPred s).eqTrans (pred_succ _))
  have hf : Γ ⊢[PRAAx] half p ≐ two * k + one := Common.two_mul_cancel c
  exact .andI odd (.andI big (par_of_rem_two (half p)
    (Multiplicative.rem_eq' (Common.two_pos (Γ := Γ)) hf two1)))

#print axioms three_mod_four

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
