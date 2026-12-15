import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalQuadraticFactorialTerms
import IPRADerivations.Analysis.Exponential.FiniteSeries.FiniteExponential
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics

/-! # Rational coefficients of a Taylor series times exp(h Z²/p)

A is a table of signed derivatives at zero. Form the rational
coefficient before taking any residues. The quadratic parameter h
is a signed integer and d is an internal degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LogarithmExponentialCoefficients (value subst_value)
open FiniteExponential (power subst_power)
open Products (fact)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalArithmetic (multiply subst_multiply)
open RationalQuadraticFactorial (admissible subst_admissible mixed_term quadratic_clear
  subst_quadraticFactorial)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def summand (p d A h j : PTm n) :=
  let i := monus d (j+j)
  multiply (normalize (value (entry A i)) (fact i))
    (normalize (power h j) (pw p j * fact j))
ipra_subst summand [subst_multiply,subst_normalize,subst_value,subst_entry,subst_power,pw,fact]

def body : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  summand (fstT u) (sndT u) (fstT v) (sndT v) (var 0)

def coefficient (p d A h : PTm n) :=
  RationalFiniteSum.sum body (succ (quo d two)) (pairT (pairT p d) (pairT A h))
ipra_subst coefficient [RationalFiniteSum.subst_sum,quo]

theorem body_at (p d A h j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (pairT (pairT p d) (pairT A h)) ≐ summand p d A h j := by
  ipra_eval [body,subst_summand]

theorem admissible_summand (p d A h j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j (quo d two)) :
    Γ ⊢[PRAAx] admissible p d (summand p d A h j) := by
  have low : Γ ⊢[PRAAx] le (j+j) d :=
    le_congr (by ipra_ring) (.eqRefl _) (Division.mul_le_of_le_quo (.eqRefl two) hj)
  have split := (eq_add_of_le low).eqTrans (add_comm _ _)
  have t := mixed_term p (monus d (j+j)) j (value (entry A (monus d (j+j)))) (power h j) hp
  ipra_rw [split.eqSymm] at t using [subst_admissible]
  exact t

theorem admissible_coefficient (p d A h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] admissible p d (coefficient p d A h) := by
  apply RationalPrimeIntegralSum.integral_of_scaled_terms _ _ _ _ _ hp
  ipra_enter [hj] with [hp] using [subst_prime,subst_natCode,subst_quadraticFactorial,quo]
  ipra_rw [body_at] using [subst_integral,subst_multiply]
  exact admissible_summand _ _ _ _ _ hp (Order.le_of_lt_succ hj)

theorem integral_coefficient (p d A h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p d)) (coefficient p d A h)) :=
  quadratic_clear p d d _ hp h3 (le_refl d) (admissible_coefficient p d A h hp)

#print axioms body_at
#print axioms admissible_summand
#print axioms admissible_coefficient
#print axioms integral_coefficient

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
