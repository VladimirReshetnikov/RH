import IPRADerivations.Combinatorics.BinomialIdentities
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Foundations.PowerTactics
import Mathlib.Data.Nat.Choose.Basic

/-! # Reading binomial coefficients at numeral indices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Binomial

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.PowerTactics (pt_num_add)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem binom_numeral (m j : ℕ) (hj : j ≤ m) :
    Γ ⊢[PRAAx] binom (num m : PTm n) (num j) ≐ num (m.choose j) := by
  induction m generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact binom_zero' _
  | succ m ih =>
    cases j with
    | zero => exact binom_zero' _
    | succ j =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj) with lt | rfl
      · rw [Nat.choose_succ_succ]
        exact (pascal_at (num_lt lt)).eqTrans
          ((congrAdd (ih j (Nat.le_of_lt lt)) (ih (j+1) lt)).eqTrans (pt_num_add _ _))
      · rw [Nat.choose_self]
        exact binom_self' _

theorem monus_numeral (m j : ℕ) (hj : j ≤ m) :
    Γ ⊢[PRAAx] monus (num m : PTm n) (num j) ≐ num (m-j) := by
  have h := pt_num_add (Γ := Γ) (m-j) j
  rw [Nat.sub_add_cancel hj] at h
  exact (congrMonus h.eqSymm (.eqRefl _)).eqTrans (add_monus _ _)

#print axioms binom_numeral
#print axioms monus_numeral

end LeanProofs.IPRA.Combinatorics.Binomial
