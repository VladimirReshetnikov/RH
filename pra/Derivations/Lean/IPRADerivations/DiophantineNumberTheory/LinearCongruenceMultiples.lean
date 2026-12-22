import IPRADerivations.DiophantineNumberTheory.LinearCongruenceSolver
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation

/-! # Detecting a multiple among solutions of a linear congruence

The congruence c·x ≡ B admits a solution divisible by r exactly
when gcd(c·r,q) divides B. At double prime-power precision a suitable
index weight forces every solution to be divisible by the prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation (cancel_index_power)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A solution divisible by `r` produces a solution with coefficient `c*r`,
even when the modulus, coefficient or divisor vanishes. -/
theorem multiple_necessary_all {q c r A B : PTm n}
    (eq : Γ ⊢[PRAAx] rem (c*A) q ≐ rem B q) (div : Γ ⊢[PRAAx] dvd r A) :
    Γ ⊢[PRAAx] dvd (gcd (c*r) q) B := by
  refine congruence_necessary_all (x := quo A r) ?_
  exact (rem_of_eq ((mul_assoc _ _ _).eqTrans
    (congrMul (.eqRefl _) (factor_of_dvd div).eqSymm))).eqTrans eq

theorem multiple_necessary (q c r A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le one r)
    (eq : Γ ⊢[PRAAx] rem (c*A) q ≐ rem B q) (div : Γ ⊢[PRAAx] dvd r A) :
    Γ ⊢[PRAAx] dvd (gcd (c*r) q) B :=
  let _ := hq
  let _ := hc
  let _ := hr
  multiple_necessary_all eq div

theorem solve_multiple (q c r B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le one r)
    (div : Γ ⊢[PRAAx] dvd (gcd (c*r) q) B) :
    Γ ⊢[PRAAx] rem (c * (r * solve q (c*r) B)) q ≐ rem B q :=
  (rem_of_eq (mul_assoc _ _ _).eqSymm).eqTrans
    (solve_of_divisible _ _ _ hq (Common.one_le_mul _ _ hc hr) div)

theorem index_solution_dvd (p d j c A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j d)
    (hc : Γ ⊢[PRAAx] le one c) (weight : Γ ⊢[PRAAx] c*p ≐ j * pw p j)
    (eq : Γ ⊢[PRAAx] rem (c*A) (pw p (d+d)) ≐ rem B (pw p (d+d)))
    (div : Γ ⊢[PRAAx] dvd (gcd (c*p) (pw p (d+d))) B) :
    Γ ⊢[PRAAx] dvd p A := by
  let q := pw p (d+d)
  let X := p * solve q (c*p) B
  have hp1 := le_trans Common.one_le_two hp.andE₁
  have hq := pw_one_le hp1 (d+d)
  have same := rem_mul_right_congr p (Common.pos_of_one_le hq)
    (eq.eqTrans (solve_multiple q c p B hq hc hp1 div).eqSymm)
  have change (x : PTm n) : Γ ⊢[PRAAx] j * pw p j * x ≐ c*x*p :=
    (congrMul weight.eqSymm (.eqRefl _)).eqTrans (by ipra_ring)
  refine (cancel_index_power p d j A X hp hj hd ?_).eqTrans (dvd_of_multiple (.eqRefl X))
  exact (rem_of_eq (change A)).eqTrans (same.eqTrans (rem_of_eq (change X).eqSymm))

#print axioms multiple_necessary
#print axioms solve_multiple
#print axioms index_solution_dvd

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
