import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # A factorial denominator with an extra prime per two degrees

A quadratic term with a simple pole at p costs at most floor(d/2)
powers of p at degree d. For p ≥ 3 the factorial still fits within
the remaining part of the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalQuadraticFactorial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul)
open LeanProofs.IPRA.Combinatorics.KummerDigits (legendre_sum)
open Products (fact)
open RationalPrimeValuation (val_prime_power)
open RationalFactorialIntegral (change_factor)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticFactorial (p d : PTm n) := pw p (quo d two) * fact d
ipra_subst quadraticFactorial [pw,quo,fact]

theorem positive (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (quadraticFactorial p d) :=
  Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    (Common.one_le_of_pos (fact_pos d))

theorem factorial_half (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (val p (fact d)) (quo d two) := by
  have width : Γ ⊢[PRAAx] le two (monus p one) := by
    apply le_of_add_le_add_right (c := one)
    exact le_congr (by ipra_ring) ((eq_add_of_le (le_trans Common.one_le_two hp.andE₁)).eqTrans (add_comm _ _)) h3
  apply Division.le_quo_of_mul_le (.eqRefl two)
  exact le_trans (mul_le_mul_right _ width)
    (le_congr (.eqRefl _) (legendre_sum hp d) (le_add_left _ _))

theorem quadratic_bound (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (val p (quadraticFactorial p d)) d := by
  have v := (val_mul hp (Common.pos_pw (Common.pos_of_two_le hp.andE₁) (quo d two))
    (fact_pos d)).eqTrans (congrAdd (val_prime_power _ _ hp) (.eqRefl _))
  refine le_congr v.eqSymm (.eqRefl _) (le_trans (add_le_add_left _ (factorial_half p d hp h3)) ?_)
  exact le_congr (by ipra_ring) (.eqRefl _) (Division.mul_quo_le (.eqRefl two))

theorem quadratic_clear (p d k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hk : Γ ⊢[PRAAx] le d k)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (quadraticFactorial p d)) x)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) x) :=
  change_factor p _ _ x hp (positive p d hp) (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    (le_congr (.eqRefl _) (val_prime_power p k hp).eqSymm (le_trans (quadratic_bound p d hp h3) hk)) hi

#print axioms positive
#print axioms factorial_half
#print axioms quadratic_bound
#print axioms quadratic_clear

end LeanProofs.IPRA.Analysis.RationalQuadraticFactorial
