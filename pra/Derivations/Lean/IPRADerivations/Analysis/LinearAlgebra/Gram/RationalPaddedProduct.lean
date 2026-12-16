import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Factoring a repeated scaled block through a square matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron_congr_matEq matKron_scale_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem padded_product (V m : PTm n) {D Y δ W M N h : PTm n}
    (hd : Γ ⊢[PRAAx] matEq (matMul D Y (N*h) (N*h) (N*h)) (blockMetric δ N h) (N*h) (N*h))
    (hw : Γ ⊢[PRAAx] matEq W (scaleMat (natCode M) δ h h) h h) :
    Γ ⊢[PRAAx] matEq (matMul V (blockMetric W N h) m (N*h) (N*h))
      (scaleMat (natCode M) (matMul (matMul V D m (N*h) (N*h)) Y m (N*h) (N*h)) m (N*h)) m (N*h) := by
  have scaled := matEq_trans (matKron_congr_matEq (matEq_refl (identityMat N) N N) hw)
    (matKron_scale_right (natCode M) _ _ N N h h)
  refine matEq_trans (matMul_congr_right V m (N*h) (N*h) scaled) ?_
  refine matEq_trans (scaleMat_mul_left _ _ _ m (N*h) (N*h)) (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  exact matEq_symm (matEq_trans (matMul_assoc V D Y m (N*h) (N*h) (N*h))
    (matMul_congr_right V m (N*h) (N*h) hd))

#print axioms padded_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
