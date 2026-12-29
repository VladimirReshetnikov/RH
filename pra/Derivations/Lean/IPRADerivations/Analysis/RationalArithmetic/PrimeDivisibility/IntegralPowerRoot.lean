import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum

/-! # Detecting local integrality from a positive power

For a nonzero rational, the valuation of its m-th power is m times
its valuation. A positive m can be cancelled from the lower bound.
The reducedness hypothesis allows this bound to test the denominator
of the original code, including when the rational is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m x : PTm n}

theorem integral_of_power (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] wellFormed x) (h : Γ ⊢[PRAAx] integral p (power x m)) :
    Γ ⊢[PRAAx] integral p x := by
  apply integral_of_nonnegative p x hp hx
  ipra_enter [nz] with [hp,hm,h]
  apply IntOrder.zle_scale_cancel hm
  exact IntOrder.zle_congr_eq (by ipra_ring) (value_power p x m hp nz).andE₂
    (value_nonnegative_of_integral hp h)

#print axioms integral_of_power

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
