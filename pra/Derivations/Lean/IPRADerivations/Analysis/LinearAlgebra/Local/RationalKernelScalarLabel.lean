import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScalarLift


/-! # Labels modulo scalar multiples of an integral kernel

The label bound depends on the corank over the field. Equal labels
on the same affine fiber give an integral kernel vector whose
scalar multiple is the difference. -/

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
open RationalIntegralAdjugate (weight subst_weight)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalPrimeValuation (nonzero)
open RationalBlockTriangular (zeroMat)
open RationalIntegralSplitting (integral_coordinates)
open RationalCosetCode (code subst_code congruent witness subst_witness)

open RationalMatrixTraceAndProjectors (matSub)

def kernelLabel (P W u v h X : PTm n) :=
  code (restrictScalar P W u v h) (nullity P (u*h) (v*h)) (readColumn P X (u*h) (v*h))

def kernelLift (P W u v h X Y : PTm n) :=
  let b := u*h
  let m := v*h
  let p := nullity P b m
  let Z := witness (restrictScalar P W u v h) p (readColumn P X b m) (readColumn P Y b m)
  matMul (head P b m) Z m p one

ipra_subst kernelLabel [subst_code,subst_restrictScalar,subst_nullity,subst_readColumn]
ipra_subst kernelLift [subst_matMul,subst_head,subst_witness,subst_restrictScalar,
  subst_nullity,subst_readColumn]

theorem kernel_label_lt (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h)
    (iw : Γ ⊢[PRAAx] integerMatrix W h) (nz : Γ ⊢[PRAAx] nonzero (determinant W h))
    (ix : Γ ⊢[PRAAx] integerRect X (v*h) one) :
    Γ ⊢[PRAAx] lt (kernelLabel P W u v h X) (pw (weight W h) (monus v (count P u v h))) := by
  have t := kernel_index field hp hw hh iw nz
  exact lt_congr (.eqRefl _) t.andE₂.andE₂
    (RationalCosetCode.code_lt t.andE₁ t.andE₂.andE₁ (read_integer P (u*h) ix))

theorem kernel_collision (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h)
    (iw : Γ ⊢[PRAAx] integerMatrix W h) (nz : Γ ⊢[PRAAx] nonzero (determinant W h))
    (ix : Γ ⊢[PRAAx] integerRect X (v*h) one) (iy : Γ ⊢[PRAAx] integerRect Y (v*h) one)
    (kill : Γ ⊢[PRAAx] matEq (matMul P (matSub X Y (v*h) one) (u*h) (v*h) one)
      (zeroMat (u*h) one) (u*h) one)
    (e : Γ ⊢[PRAAx] kernelLabel P W u v h X ≐ kernelLabel P W u v h Y) :
    let V := kernelLift P W u v h X Y
    Γ ⊢[PRAAx] integerRect V (v*h) one ⋏
      matEq (matMul P V (u*h) (v*h) one) (zeroMat (u*h) one) (u*h) one ⋏
      matEq (matSub X Y (v*h) one) (matMul (blockMetric W v h) V (v*h) (v*h) one) (v*h) one := by
  have t := kernel_index field hp hw hh iw nz
  have diff := RationalCosetCode.collision t.andE₁ t.andE₂.andE₁
    (read_integer P (u*h) ix) (read_integer P (u*h) iy) e
  exact lift_difference kill diff.andE₁ diff.andE₂ (kernel_volume field hp hw hh).andE₂.andE₁

#print axioms kernel_label_lt
#print axioms kernel_collision

end LeanProofs.IPRA.Analysis.RationalBlockRank
