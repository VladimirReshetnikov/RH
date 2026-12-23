import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarLift
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail

/-! # Logarithmic bounds and integrality for scalar lifts

The identity on a line normalizes each input rational. Rational equality
preserves its logarithmic bound. For integrality we also use that the
new code is well formed, so normalization cannot introduce a denominator
prime. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (multiply_guard)
open RationalDeterminantPrimeIntegral (integralTerms)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalLogarithmRate (absolute_cap rational_under scalarFactors)
open RationalMatrixAlgebra (integral_of_rationalEq)
open RationalPrimeValuation (integralFactors nonzero_iff_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M : PTm 2} {m u D z N : PTm n} {A : ZB}

theorem scalarFactors_of_scalar (h : Γ ⊢[PRAAx] scalarFactors M A m u D z) :
    Γ ⊢[PRAAx] scalarFactors (scalar M).factor A m u D z := by
  unfold scalarFactors
  ipra_enter [hi]
  ipra_scope i sh Δ
  have same := scalar_at (Γ := Δ) M i (sh u)
  have raw := h.allOpen.wk.impE hi
  exact rational_under _ _ _ _ _ ((nonzero_iff_of_rationalEq same).iffMpr raw.andE₁.andE₁)
    (bound_congr ((embed_eq_iff _ _).iffMpr same).eqSymm (.eqRefl _) (.eqRefl _)
      (absolute_cap _)) raw

private theorem integralTerms_of_scalar {p : PTm n}
    (hp : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.Primes.prime p)
    (row : Γ ⊢[PRAAx] integralTerms M p u m) :
    Γ ⊢[PRAAx] integralTerms (scalar M).factor p u m := by
  unfold integralTerms
  ipra_enter [hi] with [hp] using [subst_prime]
  refine integral_of_rationalEq hp ?_ (scalar_at M _ _) (row.allOpen.wk.impE hi)
  rw [factor_at]
  exact multiply_guard _ _

theorem integralFactors_of_scalar (h : Γ ⊢[PRAAx] integralFactors M m u N) :
    Γ ⊢[PRAAx] integralFactors (scalar M).factor m u N := by
  unfold integralFactors
  ipra_enter [hp,hn]
  exact integralTerms_of_scalar hp ((h.allOpen.wk.wk.impE hp).impE hn)

#print axioms scalarFactors_of_scalar
#print axioms integralFactors_of_scalar

end LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift
