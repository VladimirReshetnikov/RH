import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClassLoss

/-! # Prime charges for the two class factors

A quotient detected at one prime need not be the quotient used at
another. The ordinary charge may use H, the positive twists U, and
the level quotient H·G. The additional copies of G are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open ValuationAdd (le_val_of_dvd)
open ValuationMul (val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H U G a b c : PTm n}

def classCharge (r f p G a b c : PTm n) :=
  num 5*r*(a+b) + groupExponent r f*val p G + c

theorem class_charge_le (r f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] le one H) (hU : Γ ⊢[PRAAx] le one U) (hG : Γ ⊢[PRAAx] le one G)
    (ha : Γ ⊢[PRAAx] dvd (pw p a) H) (hb : Γ ⊢[PRAAx] dvd (pw p b) U)
    (hc : Γ ⊢[PRAAx] dvd (pw p c) (H*G)) :
    Γ ⊢[PRAAx] le (classCharge r f p G a b c)
      (val p (classInput (H*U) G (H*G) r f)) := by
  have hJ := Common.one_le_mul _ _ hH hG
  have va := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le hH) ha
  have vb := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le hU) hb
  have vc := le_val_of_dvd hp.andE₁ (Common.pos_of_one_le hJ) hc
  have v := val_mul hp (Common.pos_of_one_le hH) (Common.pos_of_one_le hU)
  have odd := le_congr (.eqRefl _) v.eqSymm (Common.add_le_add va vb)
  have all := class_value r f hp (Common.one_le_mul _ _ hH hU) hG hJ
  exact le_congr (.eqRefl _) all.eqSymm (Common.add_le_add
    (Common.add_le_add (mul_le_mul_left (num 5*r) odd) (le_refl _)) vc)

#print axioms class_charge_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
