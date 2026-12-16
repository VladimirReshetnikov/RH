import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStepVolume

/-! # Determinant invariant of the field rank scan

Each accepted pivot contributes one copy of the scalar determinant.
Compute the determinant on the image without selecting an integral
basis over the field's order. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat subst_isRatField subst_isBlockAlgMat)
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_right matMul_zero_right)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power power_zero subst_power)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A W u v h i : PTm n}

theorem start_volume (A W u v h : PTm n) :
    Γ ⊢[PRAAx] volume A W u v h (scan A u v h zero) := by
  ipra_rw [scan_zero] using [subst_volume]
  unfold volume
  dsimp only
  ipra_rw [fst_pair,snd_pair] using [subst_rationalEq,subst_determinant,subst_onImage,
    subst_matMul,subst_power]
  let m := u*h
  have empty := matMul_zero_right (Γ := Γ) m (v*h) m A
  refine rationalEq_trans (determinant_congr_matEq _ (identityMat m) m ?_)
    (rationalEq_trans (determinant_identityMat m) (rationalEq_symm (rationalEq_of_eq (power_zero _))))
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) ?_) (matAdd_zero_right _ m m)
  exact matEq_trans (matMul_congr_right _ m m m empty) (matMul_zero_right m m m _)

theorem scan_volume (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hi : Γ ⊢[PRAAx] le i v) :
    Γ ⊢[PRAAx] volume A W u v h (scan A u v h i) := by
  ipra_binduct_upto i using [subst_volume,subst_scan]
  · exact start_volume _ _ _ _ _
  · ipra_step [ih,hj] with [field,ha,hw,hi] using
      [subst_volume,subst_scan,subst_isRatField,subst_isBlockAlgMat,subst_inRegAlg]
    have lt := le_trans hj hi
    ipra_rw [scan_succ] using [subst_volume]
    exact advance_volume field ha hw lt (invariant field ha (le_of_lt lt)) ih

#print axioms scan_volume

end LeanProofs.IPRA.Analysis.RationalBlockRank
