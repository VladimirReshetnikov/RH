import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMiddleChart

/-! # Linearity of the triangular plane change over the coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero isBlockAlgMat_scale isBlockAlgMat_congr_dims)
open RationalBlockMatrices (subst_blockDiagMat subst_vcatMat subst_hcatMat)
open RationalBlockRank (stack_field hcat_field blockDiag_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalDivision (reciprocal)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a P g h : PTm n}

theorem change_linear (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (one+one) (one+one) h (change P N h) := by
  let s := reciprocal (natCode N)
  have I := isBlockAlgMat_id E a one h alg
  have upper := hcat_field (isBlockAlgMat_scale s lin) (isBlockAlgMat_zero E a one one h)
  have lower := hcat_field (isBlockAlgMat_scale s I) I
  have both := stack_field upper lower
  have dim : Γ ⊢[PRAAx] (one+one)*h ≐ h+h := by ipra_ring
  ipra_rw [dim,one_mul h] at both using [subst_isBlockAlgMat,subst_vcatMat,subst_hcatMat,
    subst_zeroMat,subst_identityMat,subst_scaleMat]
  exact both

theorem middle_linear (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one g) (lin : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) (g+one) h (middleChange P N (monus g one*h) h) := by
  let s := monus g one
  have raw := blockDiag_field (isBlockAlgMat_id E a s h alg) (change_linear N alg lin)
  have dim : Γ ⊢[PRAAx] (one+one)*h ≐ h+h := by ipra_ring
  ipra_rw [dim] at raw using [subst_isBlockAlgMat,subst_blockDiagMat]
  have size : Γ ⊢[PRAAx] s+(one+one) ≐ g+one :=
    Prf.eqTrans (by ipra_ring) (congrAdd (eq_add_of_le pos).eqSymm (.eqRefl one))
  exact isBlockAlgMat_congr_dims size size (.eqRefl _) (.eqRefl _) raw

#print axioms change_linear
#print axioms middle_linear

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
