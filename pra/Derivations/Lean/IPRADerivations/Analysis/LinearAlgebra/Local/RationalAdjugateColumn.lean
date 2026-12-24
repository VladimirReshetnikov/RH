import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # The two adjugate identities on columns

The integral adjugate uses the absolute determinant as its
scaling factor. This allows either sign of the determinant. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight adj)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)
open RationalBlockTriangular (matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_mul_right scaleMat_congr_matEq)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d X Y Z V K m : PTm n}

theorem image_zero (A r : PTm n) (hz : Γ ⊢[PRAAx] vecZero Z d) :
    Γ ⊢[PRAAx] vecZero (matMul A Z r d one) r :=
  vecZero_congr_matEq (matEq_symm (matEq_trans
    (matMul_congr_right A r d one (matEq_zeroMat_of_vecZero hz))
    (matMul_zero_right r d one A))) (vecZero_zeroMat _)

theorem scaled_identity {A B t : PTm n} (Y : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul A B d d d)
      (scaleMat (natCode t) (identityMat d) d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B Y d d one) d d one)
      (scaleMat (natCode t) Y d one) d one := by
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc A B Y d d d one),
    matMul_congr_left Y d d one eq,
    scaleMat_mul_right _ (identityMat d) Y d d one,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left Y d one)]

theorem image_adjugate (Y : PTm n) (ix : Γ ⊢[PRAAx] integerMatrix X d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X d)) :
    Γ ⊢[PRAAx] matEq (matMul X (matMul (adj X d) Y d d one) d d one)
      (scaleMat (natCode (weight X d)) Y d one) d one :=
  scaled_identity Y (RationalIntegralAdjugate.right ix nz)

theorem adjugate_image (Y : PTm n) (ix : Γ ⊢[PRAAx] integerMatrix X d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X d)) :
    Γ ⊢[PRAAx] matEq (matMul (adj X d) (matMul X Y d d one) d d one)
      (scaleMat (natCode (weight X d)) Y d one) d one :=
  scaled_identity Y (RationalIntegralAdjugate.left ix nz)

#print axioms image_zero
#print axioms scaled_identity
#print axioms image_adjugate
#print axioms adjugate_image

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
