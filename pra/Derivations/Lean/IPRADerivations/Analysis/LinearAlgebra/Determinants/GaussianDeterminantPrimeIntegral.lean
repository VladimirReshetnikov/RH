import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPrimeDivisibility
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianAgreementSums
import IPRADerivations.Core.LogicTactics

/-! A square Gaussian rational matrix integral at a prime has an integral determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity_cases digit_bound subst_count)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianScalarDeterminant (scalarDet scalar_leibniz factor_body_at rawProduct factorBody subst_factorData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sign_integral (p N w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (signPoint N w) := by
  ipra_cases parity_cases N w as [even,odd] with [hp]
  · exact qIntegral_congr p (sign_even _ _ even).eqSymm (qIntegral_qone p hp)
  · exact qIntegral_congr p (sign_odd _ _ odd).eqSymm
      (qDivisible_qnegative hp (qIntegral_qone p hp))

theorem entry_product_integral (p A m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A m m) :
    Γ ⊢[PRAAx] qIntegral p (rawProduct A m w) := by
  refine q_integral_product factorBody _ _ _ hp ?_
  ipra_enter [hi] with [h] using [subst_matIntegral,subst_factorData]
  exact qIntegral_congr _ (factor_body_at _ _ _ _).eqSymm
    (matDivisible_at h (digit_bound _ _ _ hi) hi)

theorem scalar_det_integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A m m) :
    Γ ⊢[PRAAx] qIntegral p (scalarDet A m) := by
  refine qIntegral_congr _ (scalar_leibniz _ _).eqSymm ?_
  refine q_integral_sum GaussianScalarDeterminant.signedBody _ _ _ hp ?_
  ipra_enter [_ht] with [hp,h] using [subst_prime,subst_matIntegral,subst_pairT,subst_count]
  exact qIntegral_congr _ (GaussianScalarDeterminant.signed_body_at _ _ _).eqSymm
    (q_integral_mul hp (sign_integral _ _ _ hp) (entry_product_integral _ _ _ _ hp h))

#print axioms sign_integral
#print axioms entry_product_integral
#print axioms scalar_det_integral

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
