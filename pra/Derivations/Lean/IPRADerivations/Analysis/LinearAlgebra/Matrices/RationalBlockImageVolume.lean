import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockScanVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictionVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorFactors

/-! # Restriction of a field scalar in arbitrary rational coordinates

Use the same projector to read both the rational dimension and
the determinant. Only the generating family has to be block linear.
The independent columns can come from an integral lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic matTrace_id)
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B Y L D W u v h q : PTm n}

def action (W L B v h q : PTm n) :=
  matMul L (matMul (blockMetric W v h) B (v*h) (v*h) q) q (v*h) q

theorem image_volume (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (ay : Γ ⊢[PRAAx] matEq (matMul A B (u*h) (v*h) q) Y (u*h) q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L (u*h) q (v*h)) A (u*h) (v*h))
    (inv : Γ ⊢[PRAAx] matEq (matMul D Y q (u*h) q) (identityMat q) q q) :
    let S := action W L B v h q
    let r := count A u v h
    Γ ⊢[PRAAx] q ≐ h*r ⋏
      matEq (matMul (blockMetric W u h) Y (u*h) (u*h) q) (matMul Y S (u*h) q q) (u*h) q ⋏
      rationalEq (determinant S q) (power (determinant W h) r) := by
  intro S r
  have data := invariant field ha (le_refl v)
  have pair := projector_factors (fixes_all data.andE₂.andE₁) ay ya inv
  have act := image_action ay ya (reg_commute (isRatField_comm field) hw ha)
  refine .andI ?_ (.andI act (rationalEq_trans
    (rationalEq_symm (restrict_det pair.andE₁ pair.andE₂ act)) (scan_volume field ha hw (le_refl v))))
  have tr := (matTrace_congr_matEq pair.andE₁).eqSymm.eqTrans
    ((matTrace_mul_cyclic _ _ (u*h) q).eqTrans
      ((matTrace_congr_matEq pair.andE₂).eqTrans (matTrace_id q)))
  exact natCode_inj (rationalEq_of_eq (tr.eqSymm.eqTrans data.andE₂.andE₂.andE₂))

#print axioms image_volume

end LeanProofs.IPRA.Analysis.RationalBlockRank
