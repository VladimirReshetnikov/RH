import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftCompression
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts

/-! # Gram ratios from proportional pairings

Compare two embeddings with the same number of columns. Their ambient
dimensions and metrics may differ. Multiplication by the determinant
of the first compression leaves only the second compression and the
inverse power of the proportionality factor. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_multiply_congr
  ratio_times_factor ratio_of_proportional)
open RationalLocalInversion (scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m H' V' U' m' k ρ : PTm n}

theorem compressed_nonzero
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] nonzero (determinant (compressed H V U m k) k) :=
  ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq a (determinant_compressed U h))).andE₂

variable (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (h' : Γ ⊢[PRAAx] nonzero (determinant (metricGram H' V' m' k) k))
  (hr : Γ ⊢[PRAAx] nonzero ρ)
  (e : Γ ⊢[PRAAx] matEq (pairing H' V' U' m' k) (scaleMat ρ (pairing H V U m k) k k) k k)

include h h' e in
theorem proportional :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (metricGram H' V' m' k) k)
        (determinant (compressed H' V' U' m' k) k))
      (multiply (power ρ k) (multiply (determinant (metricGram H V m k) k)
        (determinant (compressed H V U m k) k))) :=
  rationalEq_trans (determinant_scaled h' e)
    (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm (determinant_compressed U h)))

include h h' hr e

theorem determinant_times_compression :
    Γ ⊢[PRAAx] rationalEq
      (multiply (divide (determinant (metricGram H V m k) k) (determinant (metricGram H' V' m' k) k))
        (determinant (compressed H V U m k) k))
      (divide (determinant (compressed H' V' U' m' k) k) (power ρ k)) :=
  ratio_times_factor h' (value_power two ρ k prime_two hr).andE₁ (proportional h h' e)

omit h in
theorem second_nonzero (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] nonzero (determinant (compressed H' V' U' m' k) k) := by
  have p := (value_power two ρ k prime_two hr).andE₁
  have nz := (nonzero_multiply_iff _ _).iffMpr (.andI p a)
  exact ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq nz (determinant_scaled h' e))).andE₂

theorem determinant_ratio (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k)) :
    Γ ⊢[PRAAx] rationalEq
      (divide (determinant (metricGram H V m k) k) (determinant (metricGram H' V' m' k) k))
      (divide (divide (determinant (compressed H' V' U' m' k) k) (power ρ k))
        (determinant (compressed H V U m k) k)) :=
  ratio_of_proportional h' (compressed_nonzero h a) (value_power two ρ k prime_two hr).andE₁
    (proportional h h' e)

#print axioms compressed_nonzero
#print axioms proportional
#print axioms determinant_times_compression
#print axioms second_nonzero
#print axioms determinant_ratio

end LeanProofs.IPRA.Analysis.RationalLiftCompression
