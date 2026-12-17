import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeChart

/-! # Columns fixed by a plane change

The last columns of the triangular plane matrix stay fixed. This
also applies after adjoining the unchanged positive coordinates.
The columns may have any width and arbitrary entries in the final block.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat hcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat blockLowerTri matEq_vcatMat
  matMul_blockDiag_vcat matMul_vcat_left matMul_hcat_vcat matMul_zero_right
  matMul_zero_left matAdd_congr_matEq matAdd_zero_left)
open RationalLocalJacobi (vcatMat_assoc vcatMat_zeroMat matEq_dim_congr)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {k p h : PTm n}

theorem lower_fixes (A B X p h w : PTm n) :
    let Y := vcatMat (zeroMat p w) X p h w
    Γ ⊢[PRAAx] matEq (matMul (blockLowerTri A B (identityMat h) p h) Y (p+h) (p+h) w)
      Y (p+h) w := by
  intro Y
  have row (U V s : PTm n) :
      Γ ⊢[PRAAx] matEq (matMul (hcatMat U V s p h) Y s (p+h) w) (matMul V X s h w) s w :=
    matEq_trans (matMul_hcat_vcat U V (zeroMat p w) X s p h w)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_right s p w U) (matEq_refl _ _ _))
        (matAdd_zero_left _ s w))
  exact matEq_trans (matMul_vcat_left _ _ Y p h (p+h) w)
    (matEq_vcatMat (matEq_trans (row A (zeroMat p h) p) (matMul_zero_left p h w X))
      (matEq_trans (row B (identityMat h) h) (matMul_id_left X h w)))

theorem middle_fixes (P N X w : PTm n) (dim : Γ ⊢[PRAAx] p ≐ k+h) :
    let Y := vcatMat (zeroMat p w) X p h w
    Γ ⊢[PRAAx] matEq (matMul (middleChange P N k h) Y (p+h) (p+h) w) Y (p+h) w := by
  dsimp only
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_vcatMat,subst_zeroMat]
  let Z := zeroMat k w
  let V := vcatMat (zeroMat h w) X h h w
  let A := middleChange P N k h
  have split := matEq_trans (matEq_vcatMat (matEq_symm (vcatMat_zeroMat (Γ := Γ) k h w))
    (matEq_refl X h w)) (vcatMat_assoc Z (zeroMat h w) X k h h w)
  refine matEq_trans (matMul_congr_right A (k+h+h) (k+h+h) w split) ?_
  refine matEq_trans ?_ (matEq_symm split)
  ipra_rw [add_assoc k h h] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_blockDiag_vcat (identityMat k) (change P N h) Z V k (h+h) w)
    (matEq_vcatMat (matMul_id_left Z k w) (lower_fixes _ _ X h h w))

#print axioms lower_fixes
#print axioms middle_fixes

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
