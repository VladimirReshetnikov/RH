import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! # A degree annihilator at twice the truncation precision

A nonzero multiplier j costs at most j powers of p. Thus if
p^(2d) divides j*x, the coordinate x is divisible by p^j through
degree d. At degree zero the conclusion holds for every x. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_annihilation_at (p k j x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le (j+j) k) (kill : Γ ⊢[PRAAx] dvd (pw p k) (j*x)) :
    Γ ⊢[PRAAx] dvd (pw p j) x := by
  ipra_cases (zero_or_succ j) as [z,pos] with [hp,hj,kill]
  · exact Valuation.dvd_of_exponent_le (le_congr z.eqSymm (.eqRefl _) (zero_le _))
  exact ValuationMul.cancel_factor hp (Common.one_le_of_pos pos) (Valuation.val_le hp.andE₁ pos)
    (dvd_trans_all (Common.pw_dvd_of_le p hj) (dvd_congr (mul_comm _ _) kill))

theorem degree_annihilation (p d j x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j d) (kill : Γ ⊢[PRAAx] dvd (pw p (d+d)) (j*x)) :
    Γ ⊢[PRAAx] dvd (pw p j) x :=
  degree_annihilation_at _ _ _ _ hp (Common.add_le_add hj hj) kill

#print axioms degree_annihilation_at
#print axioms degree_annihilation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
