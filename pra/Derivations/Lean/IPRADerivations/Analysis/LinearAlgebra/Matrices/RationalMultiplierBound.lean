import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressionEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPairingRank
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Bounding a normalized multiplier by the operator norm

An operator bound x contributes at most xᵏ to the absolute
determinant on k columns. The remaining factor is a single
scalar comparison with the prescribed normalization Z. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (bounded)
open RationalAbsoluteProduct (abs_congr abs_mul abs_nonnegative)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (multiply)
open RationalDivision (divide divide_multiply_right positive rationalEq_of_eq rationalEq_trans
  rationalEq_symm)
open RationalGaussianEmbedding (embed bounded_abs_iff scalarOne)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrderLaws (rationalLE_mul_nonneg rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k M x Z : PTm n}

theorem multiplier_bound_of_determinant
    (bound : Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (compressed H V U m k) k)) (power x k))
    (price : Γ ⊢[PRAAx] rationalLE (multiply (power x k) (scalarAbs (divide (power M k) Z)))
      scalarOne) :
    Γ ⊢[PRAAx] bounded (embed (divide (multiplier H V U m k M) Z)) one one := by
  apply (bounded_abs_iff _ one (le_refl one)).iffMpr
  have eq := rationalEq_trans (abs_congr (rationalEq_of_eq
    (divide_multiply_right (Γ := Γ) (determinant (compressed H V U m k) k) (power M k) Z)))
    (abs_mul _ _)
  exact rationalLE_of_rationalEq_left (rationalEq_symm eq)
    (transitive (rationalLE_mul_nonneg (abs_nonnegative _) (abs_nonnegative _) bound (reflexive _))
      price)

theorem multiplier_bound_of_operator
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hm : Γ ⊢[PRAAx] nonzero M) (hx : Γ ⊢[PRAAx] positive x)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram H U m m) (scaleMat (multiply x x) H m m) m)
    (price : Γ ⊢[PRAAx] rationalLE (multiply (power x k) (scalarAbs (divide (power M k) Z)))
      scalarOne) :
    let y := multiplier H V U m k M
    Γ ⊢[PRAAx] nonzero y ⋏ bounded (embed (divide y Z)) one one := by
  have hg := gram_of_pairing hs hp ha
  exact .andI (multiplier_nonzero hg ha hm)
    (multiplier_bound_of_determinant (abs_determinant_le_of_operator hs hp hg hx bound) price)

#print axioms multiplier_bound_of_determinant
#print axioms multiplier_bound_of_operator

end LeanProofs.IPRA.Analysis.RationalLiftCompression
