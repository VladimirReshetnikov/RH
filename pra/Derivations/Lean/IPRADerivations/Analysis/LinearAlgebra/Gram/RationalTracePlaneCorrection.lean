import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceClearedPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneExtension

/-! # The correction that fixes the negative coordinate

Write the negative coordinate as Rx + y in the plane basis.
A change x ↦ Ax requires adding (R − RA)x to y. This uses only
the last positive block and the scale, independently of the similarity.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockPartitions (lower bot subst_lower)
open RationalBlockTriangular (zeroMat subst_zeroMat blockLowerTri matEq_hcatMat matMul_zero_right
  matMul_hcat_vcat matAdd_congr_matEq matAdd_zero_left matAdd_comm)
open RationalDivision (reciprocal subst_reciprocal)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalJacobi (hcatMat_assoc matAdd_hcatMat matEq_dim_congr)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k p h : PTm n}

def lastPositive (N k h : PTm n) :=
  hcatMat (zeroMat h k) (scaleMat (reciprocal (natCode N)) (identityMat h) h h) h k h

def correction (A N k p h : PTm n) :=
  let R := lastPositive N k h
  matSub R (matMul R A h p p) h p

ipra_subst lastPositive [subst_hcatMat,subst_zeroMat,subst_scaleMat,subst_reciprocal,subst_natCode,
  subst_identityMat]
ipra_subst correction [subst_lastPositive,subst_matMul,subst_matSub]

theorem negative_row (P N : PTm n) (dim : Γ ⊢[PRAAx] p ≐ k+h) :
    Γ ⊢[PRAAx] matEq (matMul (lower p h) (middleChange P N k h) h (p+h) (p+h))
      (hcatMat (lastPositive N k h) (identityMat h) h p h) h (p+h) := by
  let I := identityMat h
  let s := reciprocal (natCode N)
  let Q := scaleMat s I h h
  let Z := zeroMat h k
  have row := bot (Γ := Γ) (hcatMat (scaleMat s P h h) (zeroMat h h) h h h)
    (hcatMat Q I h h h) h h (h+h)
  have last := matEq_trans (lower_projection (Γ := Γ) P N k h)
    (matEq_hcatMat (matEq_refl Z h k) row)
  have assoc := matEq_dim_congr (.eqRefl _) (add_assoc k h h) (hcatMat_assoc (Γ := Γ) Z Q I h k h h)
  ipra_rw [dim,add_assoc k h h] using [subst_matEq,subst_matMul,subst_lower,subst_hcatMat]
  exact matEq_trans last (matEq_symm assoc)

theorem correction_fixes (A N k p h : PTm n) :
    let R := lastPositive N k h
    let L := hcatMat R (identityMat h) h p h
    let U := blockLowerTri A (correction A N k p h) (identityMat h) p h
    Γ ⊢[PRAAx] matEq (matMul L U h (p+h) (p+h)) L h (p+h) := by
  intro R L U
  let B := correction A N k p h
  let I := identityMat h
  let Z := zeroMat p h
  let V := matMul R A h p p
  refine matEq_trans (matMul_hcat_vcat R I _ _ h p h (p+h)) ?_
  have left := matEq_trans (matMul_hcat_right (Γ := Γ) R A Z h p p h)
    (matEq_hcatMat (matEq_refl V h p) (matMul_zero_right h p h R))
  refine matEq_trans (matAdd_congr_matEq left (matMul_id_left (hcatMat B I h p h) h (p+h))) ?_
  exact matEq_trans (matAdd_hcatMat V _ B I h p h)
    (matEq_hcatMat (matEq_trans (matAdd_comm V B h p) (matAdd_sub_cancel R V h p))
      (matAdd_zero_left I h h))

#print axioms negative_row
#print axioms correction_fixes

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
