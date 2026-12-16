import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinatesAction


/-! # The determinant of a field scalar on a saturated kernel

Use the trace of the kernel projection to identify the field
dimension in the determinant formula with the corank. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralSplitting (head coords nullity construct subst_head subst_coords subst_nullity)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K D E a u v h W p m b T X Y : PTm n}

open RationalIntegralSplitting (coords_head recover)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalBlockTriangular (zeroMat)

theorem kernel_volume (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h) :
    let m := v*h
    let b := u*h
    let p := nullity P b m
    let K := head P b m
    let S := restrictScalar P W u v h
    let r := monus v (count P u v h)
    Γ ⊢[PRAAx] p ≐ h*r ⋏
      matEq (matMul (blockMetric W v h) K m m p) (matMul K S m p p) m p ⋏
      rationalEq (determinant S p) (power (determinant W h) r) := by
  intro m b p K S r
  let D := coords P b m
  let Z := projection P u v h
  have spl := construct (Γ := Γ) P b m
  have inv := coords_head (Γ := Γ) P b m
  have kill : Γ ⊢[PRAAx] matEq (matMul P K b m p) (zeroMat b p) b p :=
    spl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have proj := kernel_field field hp
  have span := recover spl proj.andE₂
  have size := kernel_width field hp inv kill span
  have vol := image_volume field proj.andE₁ hw (projection_fixed kill) span inv
  have dim := Common.mul_cancel_eq (Common.pos_of_one_le hh) (vol.andE₁.eqSymm.eqTrans size)
  have act := vol.andE₂.andE₁
  have coord := coordinate_action inv act
  refine .andI size (.andI (matEq_trans act
    (matMul_congr_right K m p p (matEq_symm coord))) ?_)
  have e := rationalEq_trans (determinant_congr_matEq _ _ p coord) vol.andE₂.andE₂
  ipra_rw [dim] at e using [RationalArgmin.subst_rationalEq,RationalScalarPowerGaussianEmbedding.subst_power]
  exact e

#print axioms kernel_volume

end LeanProofs.IPRA.Analysis.RationalBlockRank
