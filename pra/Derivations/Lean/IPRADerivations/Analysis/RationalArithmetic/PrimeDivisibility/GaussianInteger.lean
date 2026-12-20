import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianRationalIntegralRows
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Gaussian

/-! Gaussian rationals whose two denominators multiply to one are integral at every prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one p_pos)
open GaussianRationalIntegralRows (integral)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gaussian_integer_at_prime (p z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] integral z) : Γ ⊢[PRAAx] qIntegral p z := by
  have no : Γ ⊢[PRAAx] neg (dvd p (denominatorOf (fstT z) * denominatorOf (sndT z))) :=
    .impI ((not_dvd_one hp.andE₁).wk.impE (dvd_congr hz.wk Prf.hyp0))
  have pos := p_pos hp.andE₁
  exact .andI
    (sDivisible_zero_exp (.impI (no.wk.impE (dvd_mul' pos.wk _ Prf.hyp0))))
    (sDivisible_zero_exp (.impI (no.wk.impE (dvd_congr (mul_comm _ _) (dvd_mul' pos.wk _ Prf.hyp0)))))

#print axioms gaussian_integer_at_prime

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
