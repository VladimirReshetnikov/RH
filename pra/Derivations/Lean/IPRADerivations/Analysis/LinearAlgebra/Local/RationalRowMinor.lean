import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSurjectiveSection

/-! # Selecting a nonsingular row minor

A left inverse makes the transposed matrix surjective. Select a basis
of its columns, then transpose the resulting square minor. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (determinant_transpose transpose_identityMat)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (columnSelector integer_selection selected_factorization
  subst_columnSelector subst_coordinates subst_reader)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_minor {P q e : PTm n} (full : Γ ⊢[PRAAx] rank P q e ≐ q) :
    let J := columnSelector (identityMat q) P q e q
    Γ ⊢[PRAAx] integerRect J e q ⋏ nonzero (determinant (matMul P J q e q) q) := by
  have sg := sym (Γ := Γ) q
  have pg := pivots (Γ := Γ) q
  have ij := integer_selection _ P _ e sg pg
  have fac := selected_factorization _ P _ e sg pg
  dsimp only at fac
  unfold rank at full
  ipra_rw [full] at ij using [subst_integerRect,subst_columnSelector]
  ipra_rw [full] at fac using
    [subst_matEq,subst_matMul,subst_columnSelector,subst_coordinates,subst_reader,subst_identityMat]
  have left := matEq_trans (matMul_congr_right _ q q q fac.andE₁) fac.andE₂.andE₂
  exact .andI ij (nonzero_det_of_left_inverse _ _ q left)

theorem row_minor {A L e q : PTm n}
    (left : Γ ⊢[PRAAx] matEq (matMul L A q e q) (identityMat q) q q) :
    let J := columnSelector (identityMat q) (transpose A e q) q e q
    Γ ⊢[PRAAx] rank (transpose A e q) q e ≐ q ⋏ integerRect J e q ⋏
      nonzero (determinant (matMul (transpose J e q) A q e q) q) := by
  let J := columnSelector (identityMat q) (transpose A e q) q e q
  have right := matEq_trans (matEq_symm (transpose_matMul L A q e q))
    (matEq_trans (transpose_congr_matEq left) (transpose_identityMat q))
  have full := (surjective right).andE₁
  have sel := column_minor full
  have flip := matEq_trans (transpose_matMul (Γ := Γ) (transpose A e q) J q e q)
    (matMul_congr_right _ q e q (transpose_transpose A e q))
  have nz := nonzero_of_rationalEq sel.andE₂ (determinant_transpose _ q)
  exact .andI full (.andI sel.andE₁ (nonzero_of_rationalEq nz
    (determinant_congr_matEq _ _ q (matEq_symm flip))))

#print axioms column_minor
#print axioms row_minor

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
