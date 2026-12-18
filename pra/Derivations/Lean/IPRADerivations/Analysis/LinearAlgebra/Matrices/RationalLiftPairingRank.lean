import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftFamilyImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Recover injection from a tested pairing

An invertible Vᵀ H U V supplies a left inverse for V, independently of
the rank of U. With positive ambient metrics this certifies both Gram
determinants in the image comparison from a single pairing test. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalRowIndependence (transpose)
open RationalDivision (rationalEq_trans)
open RationalFullRankSolver (fullColumns full_of_left_inverse gram_of_rank)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero value_multiply value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k G W T b ρ : PTm n}

theorem full_of_pairing (h : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] fullColumns V m k := by
  let A := matMul (transpose V m k) H k m m
  let B := ratInv (pairing H V U m k) k
  exact full_of_left_inverse (matEq_trans (matMul_assoc B (matMul A U k m m) V k k m k)
    (matEq_trans (matMul_congr_right B k k k (matMul_assoc A U V k m m k))
      (ratInv_mul_left _ _ h)))

theorem gram_of_pairing (sym : Γ ⊢[PRAAx] symmetric H m)
    (pos : Γ ⊢[PRAAx] positivePivots H m)
    (h : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k) :=
  symmetric_positive_nonzero _ _ (metricGram_symmetric _ _ _ _ sym)
    (gram_of_rank _ _ _ _ sym pos (full_of_pairing h))

theorem partner_pairing_nonzero (hr : Γ ⊢[PRAAx] nonzero ρ)
    (e : Γ ⊢[PRAAx] matEq (pairing G W T b k) (scaleMat ρ (pairing H V U m k) k k) k k)
    (h : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] nonzero (determinant (pairing G W T b k) k) :=
  nonzero_of_rationalEq
    (value_multiply two _ _ prime_two (value_power two ρ k prime_two hr).andE₁ h).andE₁
    (rationalEq_trans (determinant_congr_matEq _ _ _ e) (determinant_scaleMat _ _ _))

theorem paired_grams (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (gs : Γ ⊢[PRAAx] symmetric G b) (gp : Γ ⊢[PRAAx] positivePivots G b)
    (hr : Γ ⊢[PRAAx] nonzero ρ)
    (e : Γ ⊢[PRAAx] matEq (pairing G W T b k) (scaleMat ρ (pairing H V U m k) k k) k k)
    (h : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k) ⋏
      nonzero (determinant (metricGram G W b k) k) :=
  .andI (gram_of_pairing hs hp h) (gram_of_pairing gs gp (partner_pairing_nonzero hr e h))

#print axioms full_of_pairing
#print axioms gram_of_pairing
#print axioms partner_pairing_nonzero
#print axioms paired_grams

end LeanProofs.IPRA.Analysis.RationalLiftCompression
