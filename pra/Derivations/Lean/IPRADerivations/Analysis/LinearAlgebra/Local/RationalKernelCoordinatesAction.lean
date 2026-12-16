import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelRetraction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockImageVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator

/-! # Scalar action in the computed integral kernel basis

The kernel has a projection over the field and a possibly different
integral retraction. Use the latter to keep the coordinate matrix
integral and the former to compute its determinant. -/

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

open RationalIntegralBlocks (integer_kron integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)

def restrictScalar (P W u v h : PTm n) :=
  let b := u*h
  let m := v*h
  let p := nullity P b m
  matMul (coords P b m) (matMul (blockMetric W v h) (head P b m) m m p) p m p

ipra_subst restrictScalar [subst_matMul,subst_coords,subst_head,subst_blockMetric,subst_nullity]

theorem restrict_integer (P u v : PTm n) (iw : Γ ⊢[PRAAx] integerMatrix W h) :
    Γ ⊢[PRAAx] integerMatrix (restrictScalar P W u v h) (nullity P (u*h) (v*h)) := by
  have s := construct (Γ := Γ) P (u*h) (v*h)
  exact integer_mul s.andE₂.andE₂.andE₂.andE₁
    (integer_mul (integer_kron (integer_identity v) iw) s.andE₂.andE₁)

theorem coordinate_action (inv : Γ ⊢[PRAAx] matEq (matMul D K p m p) (identityMat p) p p)
    (eq : Γ ⊢[PRAAx] matEq (matMul W K m m p) (matMul K T m p p) m p) :
    Γ ⊢[PRAAx] matEq (matMul D (matMul W K m m p) p m p) T p p :=
  matEq_trans (matMul_congr_right D p m p eq)
    (matEq_trans (matEq_symm (matMul_assoc D K T p m p p))
      (matEq_trans (matMul_congr_left T p p p inv) (matMul_id_left T p p)))

#print axioms restrict_integer
#print axioms coordinate_action

end LeanProofs.IPRA.Analysis.RationalBlockRank
