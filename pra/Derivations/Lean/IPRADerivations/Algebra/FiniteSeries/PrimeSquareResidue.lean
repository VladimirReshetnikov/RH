import IPRADerivations.Algebra.FiniteSeries.DivisibleShift
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareInput
import IPRADerivations.Combinatorics.FactorialSquareUnit

/-! # A prime-square derivative criterion without a factorial

The cofactor of (p²)! is one modulo p. In a test modulo p^(p+1)
its product with p^p can therefore be replaced by p^p. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.FactorialSquareUnit

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def primeSquareResidue (p k F A B : PTm n) :=
  let q := pw p k
  coeffDivisible q F (pw p (succ p)) (coeffAdd q F A (coeffScale q F (pw p p) B))
omit [Coefficients] in
ipra_subst primeSquareResidue [subst_coeffDivisible,subst_coeffAdd,subst_coeffScale,pw]

theorem prime_square_input_of_residue (p k F A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] primeSquareResidue p k F A B) :
    Γ ⊢[PRAAx] primeSquareInput p k F A B := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hu := fact_prime_square_cofactor_one hp
  dsimp only [primeSquareResidue] at test
  ipra_rw [pw_succ p p] at test using [subst_coeffDivisible]
  have h := coeff_divisible_shift _ _ _ _ _ _ _ (pw_one_le pos k) pos hu test
  have e := (congrAp2 powF (succ_eq_add_one (Γ := Γ) p) (.eqRefl p)).eqSymm.eqTrans (pw_succ p p)
  ipra_rw [e.eqSymm] at h using [subst_coeffDivisible,subst_coeffAdd,subst_coeffScale]
  exact h

#print axioms prime_square_input_of_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
