import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockImagePair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralVolume

/-! # Exact divisibility of an integral pairing on a field subspace

When the metric is obtained by a scalar action on another integral
form, the absolute determinant contains the scalar norm raised to
the field dimension. Compute the quotient without dividing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B X Y L D W u v h q G H d : PTm n}

theorem image_index (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (ay : Γ ⊢[PRAAx] matEq (matMul A B (u*h) (v*h) q) Y (u*h) q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L (u*h) q (v*h)) A (u*h) (v*h))
    (inv : Γ ⊢[PRAAx] matEq (matMul D Y q (u*h) q) (identityMat q) q q)
    (eq : Γ ⊢[PRAAx] matEq G (matMul H (blockMetric W u h) (u*h) (u*h) (u*h)) (u*h) (u*h))
    (norm : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant W h)) (natCode d))
    (ig : Γ ⊢[PRAAx] integerMatrix (pairing G X Y (u*h) q) q)
    (ih : Γ ⊢[PRAAx] integerMatrix (pairing H X Y (u*h) q) q)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (pairing G X Y (u*h) q) q)) :
    let r := count A u v h
    let U := magnitude (determinant (pairing G X Y (u*h) q) q)
    let V := magnitude (determinant (pairing H X Y (u*h) q) q)
    Γ ⊢[PRAAx] q ≐ h*r ⋏ U ≐ V*pw d r ⋏ le one V ⋏ le (pw d r) U := by
  intro r U V
  have prod := image_pair X field ha hw ay ya inv eq
  have fact := integral_multiple prod.andE₂ (determinant_denominator_one _ q ih)
    (determinant_denominator_one _ q ig) norm
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl one) fact nz)
  exact .andI prod.andE₁ (.andI fact (.andI pos
    (le_congr (one_mul _) fact.eqSymm (mul_le_mul_right (pw d r) pos))))

#print axioms image_index

end LeanProofs.IPRA.Analysis.RationalBlockRank
