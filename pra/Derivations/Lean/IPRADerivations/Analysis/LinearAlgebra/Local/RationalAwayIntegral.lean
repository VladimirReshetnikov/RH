import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPrimes

/-! # Automatic integrality at primes above a matrix code

Every stored denominator is positive and bounded by the successor of
the matrix code. A well-formed matrix with the same rational entries
therefore inherits the same cutoff, regardless of its own code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral denominator_bound)
open RationalMatrixAlgebra
open RationalNormalForm (denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B : PTm n}

theorem integral_above_code (m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] lt (succ A) p) : Γ ⊢[PRAAx] integralRect p A m k := by
  unfold integralRect integralRectRow
  ipra_enter [_hi,_hj] with [hp,large] using [subst_integral,subst_cell,subst_prime]
  exact .impI (lt_irrefl _ _ (lt_of_lt_of_le large.wk (le_trans
    (dvd_le' (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁.wk))
      Prf.hyp0 (Common.pos_of_one_le (denominator_positive _))) (denominator_bound _ _ _))))

theorem integral_above_equal_code (m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] lt (succ A) p) (wf : Γ ⊢[PRAAx] wellFormedRect B m k)
    (eq : Γ ⊢[PRAAx] matEq B A m k) : Γ ⊢[PRAAx] integralRect p B m k :=
  integralRect_congr_matEq p B A m k hp wf eq (integral_above_code m k hp large)

#print axioms integral_above_code
#print axioms integral_above_equal_code

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
