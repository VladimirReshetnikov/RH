import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-! # A degree annihilator at twice the truncation precision

A nonzero multiplier j costs at most j powers of p. Thus if
p^(2d) divides j*x, the coordinate x is divisible by p^j through
degree d. At degree zero the conclusion holds for every x. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_annihilation_at (p k j x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le (j+j) k) (kill : Γ ⊢[PRAAx] dvd (pw p k) (j*x)) :
    Γ ⊢[PRAAx] dvd (pw p j) x := by
  ipra_cases (zero_or_succ j) as [z,pos] with [hp,hj,kill]
  · exact (congrAp2 remF (.eqRefl x) ((congrAp2 powF z (.eqRefl p)).eqTrans (pw_zero _))).eqTrans
      (Euler.rem_one _)
  ipra_cases (zero_or_succ x) as [z,hx] with [hp,hj,kill,pos]
  · exact (congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)
  have low := ValuationAdd.le_val_of_dvd hp.andE₁ (Common.pos_mul pos hx) kill
  have high := dvd_le' (Valuation.pw_val_pos hp.andE₁) Valuation.val_dvd pos
  have cost := le_trans (le_of_lt (Valuation.lt_pw hp.andE₁ (val p j))) high
  have split := (ValuationMul.val_mul hp pos hx).eqTrans (add_comm _ _)
  refine ValuationAdd.dvd_of_le_val hp.andE₁ (le_of_add_le_add_right (c := val p j) ?_)
  exact le_trans (add_le_add_left _ cost) (le_trans hj (le_congr (.eqRefl _) split low))

theorem degree_annihilation (p d j x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j d) (kill : Γ ⊢[PRAAx] dvd (pw p (d+d)) (j*x)) :
    Γ ⊢[PRAAx] dvd (pw p j) x :=
  degree_annihilation_at _ _ _ _ hp (Common.add_le_add hj hj) kill

#print axioms degree_annihilation_at
#print axioms degree_annihilation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
