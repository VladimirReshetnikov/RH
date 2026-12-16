import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockHcat
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Block algebra structure of an identity with a scalar border -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero isBlockAlgMat_congr_matEq isBlockAlgMat_scale)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat subst_vcatMat subst_hcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockRank (stack_field hcat_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalBorderScale (border)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h : PTm n}

theorem RationalBlockRank.blockDiag_field {A B u v : PTm n}
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u u h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a v v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (u+v) (u+v) h (blockDiagMat A B (u*h) (v*h)) := by
  have dim : Γ ⊢[PRAAx] (u+v)*h ≐ u*h+v*h := by ipra_ring
  have rows := stack_field (hcat_field ha (isBlockAlgMat_zero E a u v h))
    (hcat_field (isBlockAlgMat_zero E a v u h) hb)
  ipra_rw [dim] at rows using [subst_isBlockAlgMat,subst_vcatMat,subst_hcatMat,subst_zeroMat]
  refine isBlockAlgMat_congr_matEq ?_ rows
  ipra_rw [dim] using [subst_matEq,subst_blockDiagMat,subst_vcatMat,subst_hcatMat,subst_zeroMat]
  exact matEq_symm (block_rows A B (u*h) (v*h))

theorem RationalMetricGraph.border_linear (N g : PTm n)
    (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) (g+one) h
      (blockDiagMat (identityMat (g*h)) (border N h) (g*h) h) := by
  have diag := RationalBlockRank.blockDiag_field (isBlockAlgMat_id E a g h alg)
    (isBlockAlgMat_scale (natCode N) (isBlockAlgMat_id E a one h alg))
  ipra_rw [one_mul h] at diag using [subst_isBlockAlgMat,subst_blockDiagMat,
    subst_identityMat,subst_scaleMat,subst_natCode]
  exact diag

#print axioms RationalBlockRank.blockDiag_field
#print axioms RationalMetricGraph.border_linear

end LeanProofs.IPRA.Analysis
