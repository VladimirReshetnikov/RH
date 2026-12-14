import IPRADerivations.Algebra.FiniteSeries.RawScalarInput
import IPRADerivations.Combinatorics.FactorialPrimeSquare
import IPRADerivations.Combinatorics.FactorialValuationBound
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # A raw derivative test at degree p squared

For m = p² the valuation of m! is p + 1. The derivative A is
tested modulo p^(p+1), using the unit part u of m!. The target
coefficient B occurs only in the last digit of this test. -/

set_option autoImplicit false
set_option maxHeartbeats 1620000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_power_inverse)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.FactorialValuationBound (factorial_valuation_lt)
open LeanProofs.IPRA.Combinatorics.FactorialPrimeSquare
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def primeSquareInput (p k F A B : PTm n) :=
  let q := pw p k
  let u := quo (fact (p*p)) (pw p (p+one))
  coeffDivisible q F (pw p (p+one)) (coeffAdd q F A (coeffScale q F (pw p p * u) B))
omit [Coefficients] in
ipra_subst primeSquareInput [subst_coeffDivisible,subst_coeffAdd,subst_coeffScale,pw,fact,quo]

variable [ModularCoefficients]

theorem prime_square_input (p d F w A B T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le (p*p) d)
    (clear : Γ ⊢[PRAAx] rem (w*fact (p*p)) (pw p (d+d)) ≐ rem (pw p (p*p)) (pw p (d+d)))
    (row : Γ ⊢[PRAAx] entry T (p*p) ≐ coeffScale (pw p (d+d)) F w A)
    (test : Γ ⊢[PRAAx] primeSquareInput p (d+d) F A B) :
    Γ ⊢[PRAAx] scalarInputTest p (d+d) F (p*p) T B := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hsq := Common.one_le_mul _ _ pos pos
  have hk := le_trans (le_trans hsq hm) (le_add_right d d)
  have val := le_congr (val_fact_prime_square hp) (.eqRefl _)
    (le_of_lt (factorial_valuation_lt p (p*p) hp hsq))
  have room := Common.add_le_add hm (le_trans val hm)
  have inv := prime_power_inverse p (d+d) _ hp hk (fact_prime_square_cofactor_nonzero hp)
  refine raw_scalar_input _ _ _ _ _ _ _ _ _ _ _ _ pos (le_add_left one p) room
    (fact_prime_square_eq hp) inv clear row ?_
  have e : Γ ⊢[PRAAx] pred (p+one) ≐ p := (congrPred (succ_eq_add_one p).eqSymm).eqTrans (pred_succ _)
  ipra_rw [e] using [subst_coeffDivisible,subst_coeffAdd,subst_coeffScale,pw,quo]
  exact test

#print axioms prime_square_input

end LeanProofs.IPRA.Algebra.FiniteSeries
