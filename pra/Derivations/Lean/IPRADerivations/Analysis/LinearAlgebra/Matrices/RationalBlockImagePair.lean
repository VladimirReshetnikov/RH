import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockImageVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedPair

/-! # A field scalar contributes one norm per dimension to a pairing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B Y L D W u v h q G H : PTm n}

theorem image_pair (X : PTm n) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (ay : Γ ⊢[PRAAx] matEq (matMul A B (u*h) (v*h) q) Y (u*h) q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L (u*h) q (v*h)) A (u*h) (v*h))
    (inv : Γ ⊢[PRAAx] matEq (matMul D Y q (u*h) q) (identityMat q) q q)
    (eq : Γ ⊢[PRAAx] matEq G (matMul H (blockMetric W u h) (u*h) (u*h) (u*h)) (u*h) (u*h)) :
    let r := count A u v h
    Γ ⊢[PRAAx] q ≐ h*r ⋏ rationalEq (determinant (pairing G X Y (u*h) q) q)
      (multiply (determinant (pairing H X Y (u*h) q) q) (power (determinant W h) r)) := by
  have size := image_volume field ha hw ay ya inv
  exact .andI size.andE₁ (rationalEq_trans (restricted_pair X eq size.andE₂.andE₁)
    (rationalEq_multiply_congr (rationalEq_refl _) size.andE₂.andE₂))

#print axioms image_pair

end LeanProofs.IPRA.Analysis.RationalBlockRank
