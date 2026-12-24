import IPRADerivations.Algebra.PowerDifference

/-! # Geometric sums at distinct roots modulo a prime

Equal powers make the divided difference a fixed point of the two
multipliers. If their residues differ, the divided difference vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_succ power_diff)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q x y w s l : PTm n}

theorem dvd_gd_of_power_eq (hq : Γ ⊢[PRAAx] prime q)
    (eq : Γ ⊢[PRAAx] rem (pw x l) q ≐ rem (pw y l) q)
    (ne : Γ ⊢[PRAAx] neg (rem x q ≐ rem y q)) :
    Γ ⊢[PRAAx] dvd q (gd x y l) := by
  let S := gd x y l
  have balance : Γ ⊢[PRAAx] S*x + pw y l ≐ S*y + pw x l := by
    unfold S
    ipra_lc -natEq (power_diff (Γ := Γ) x y l)
  have same := rem_of_balanced_add (prime_eq_succ_pred hq) balance
    (.eqRefl (S*y + pw x l)) eq.eqSymm (.eqRefl _)
  refine .orE (eq_or_ne (rem S q) zero) .hyp0 (.botE _ (ne.wk.impE ?_))
  exact Gcd.rem_mul_cancel_of_coprime (Gcd.coprime_symm (gcd_prime hq.wk .hyp0)) same.wk

theorem dvd_root_power_sum (hq : Γ ⊢[PRAAx] prime q)
    (period : Γ ⊢[PRAAx] rem (pw (pw w s) l) q ≐ one)
    (ne : Γ ⊢[PRAAx] neg (rem (pw w s) q ≐ one)) :
    Γ ⊢[PRAAx] dvd q (gd one (pw w s) l) := by
  have small := Euler.rem_small hq.andE₁ (j := one) hq.andE₁
  exact dvd_gd_of_power_eq hq
    ((rem_of_eq (Order.pw_one_base l)).eqTrans (small.eqTrans period.eqSymm))
    (.impI (ne.wk.impE (Prf.hyp0.eqSymm.eqTrans small.wk)))

theorem root_power_sum_succ (w s b : PTm n) :
    Γ ⊢[PRAAx] gd one (pw w s) (succ b) ≐ gd one (pw w s) b + pw w (b*s) :=
  (gd_succ _ _ _).eqTrans (congrAdd (one_mul _)
    ((pw_pow w s b).eqTrans (congrAp2 powF (mul_comm s b) (.eqRefl _))))

#print axioms dvd_gd_of_power_eq
#print axioms dvd_root_power_sum
#print axioms root_power_sum_succ

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
