import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSurjectiveSection

/-! # Saturating an independent family of rational columns

Transpose the integral projection of the row matrix. The integral
section becomes a reader on the ambient lattice, recovering the
coordinates of the original family in a primitive basis. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Analysis.RationalSaturation

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (determinant_transpose transpose_identityMat)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegralProjection (projection sectionOf selected surjective subst_sectionOf)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X L b p : PTm n}

def basis (X b p : PTm n) :=
  transpose (RationalIntegralProjection.map (transpose X b p) p b) p b

def reader (X b p : PTm n) :=
  transpose (sectionOf (transpose X b p) p b) b p

ipra_subst basis [subst_transpose,RationalIntegralProjection.subst_map]
ipra_subst reader [subst_transpose,subst_sectionOf]

theorem saturated (left : Γ ⊢[PRAAx] matEq (matMul L X p b p) (identityMat p) p p) :
    let K := basis X b p
    let D := reader X b p
    Γ ⊢[PRAAx] integerRect K b p ⋏ integerRect D p b ⋏
      matEq (matMul D K p b p) (identityMat p) p p ⋏
      matEq (matMul K (matMul D X p b p) b p p) X b p ⋏
      nonzero (determinant (matMul D X p b p) p) := by
  intro K D
  let P := transpose X b p
  let B := RationalIntegralProjection.map P p b
  let H := sectionOf P p b
  have right := matEq_trans (matEq_symm (transpose_matMul L X p b p))
    (matEq_trans (transpose_congr_matEq left) (transpose_identityMat p))
  have full := surjective (P := P) right
  have width := full.andE₁
  have proj := selected (Γ := Γ) P p b
  unfold projection at proj
  ipra_rw [width] at proj using
    [subst_integerRect,subst_matEq,subst_matMul,subst_identityMat]
  have inv := matEq_trans (matEq_symm (transpose_matMul B H p b p))
    (matEq_trans (transpose_congr_matEq proj.andE₂.andE₂.andE₁) (transpose_identityMat p))
  have flip := matEq_trans (transpose_matMul (Γ := Γ) P H p b p)
    (matMul_congr_right D p b p (transpose_transpose X b p))
  have back := matEq_trans (matMul_congr_right K b p p (matEq_symm flip))
    (matEq_trans (matEq_symm (transpose_matMul _ B p p b))
      (matEq_trans (transpose_congr_matEq proj.andE₂.andE₂.andE₂) (transpose_transpose X b p)))
  have nz := nonzero_of_rationalEq full.andE₂ (determinant_transpose _ p)
  exact .andI (integer_transpose proj.andE₁) (.andI (integer_transpose proj.andE₂.andE₁)
    (.andI inv (.andI back (nonzero_of_rationalEq nz
      (determinant_congr_matEq _ _ p (matEq_symm flip))))))

#print axioms saturated

end LeanProofs.IPRA.Analysis.RationalSaturation
