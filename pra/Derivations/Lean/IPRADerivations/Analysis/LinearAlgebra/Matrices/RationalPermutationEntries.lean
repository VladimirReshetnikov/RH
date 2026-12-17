import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Local integrality of row selections

Each selected entry is an original entry. The selection therefore
preserves integrality even if some rows repeat. For a permutation the
two selections of the identity form a locally unimodular pair. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open RationalPermutationSum (permutes)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixAlgebra (integralRect integralRectRow subst_integralRect integralRect_at
  integral_congr integralRect_identityMat unimodular)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {ℓ N K z A : PTm n}

theorem select_integral (range : Γ ⊢[PRAAx] boundedRange p N z)
    (h : Γ ⊢[PRAAx] integralRect ℓ A N K) :
    Γ ⊢[PRAAx] integralRect ℓ (selectRows p N z A) N K := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [range,h] using [subst_boundedRange,subst_integralRect,
    subst_integral,subst_cell,subst_selectRows]
  exact integral_congr (.eqRefl _) (select_at _ _ _ _ hi).eqSymm
    (integralRect_at h (range_at _ _ _ _ range hi) hj)

theorem matrix_integral (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime ℓ) (range : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] integralRect ℓ (matrix p N z) N N :=
  select_integral range (integralRect_identityMat ℓ N hp)

theorem matrix_unimodular (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime ℓ) (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] unimodular ℓ (matrix p N z) (matrix q N z) N :=
  .andI (matrix_integral hp perm.andE₁) (.andI (matrix_integral hp perm.andE₂.andE₁)
    (.andI (mul_inverse perm.andE₁ perm.andE₂.andE₂.andE₁)
      (mul_inverse perm.andE₂.andE₁ perm.andE₂.andE₂.andE₂)))

#print axioms select_integral
#print axioms matrix_integral
#print axioms matrix_unimodular

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
