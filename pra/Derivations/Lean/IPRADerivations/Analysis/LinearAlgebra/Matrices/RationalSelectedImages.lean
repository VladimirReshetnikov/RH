import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange

/-! # Applying a map to the selected block

Selection commutes with evaluation at the recorded indices. No
independence assumption is needed on the images of the columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockMatrices (subMat subst_subMat)
open RationalSelectedColumns (selected_at)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch colVec subst_colVec
  rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (subst_quadForm)
open RationalArgmin (subst_rationalLE)
open private colVec_eq_subMat_colVec quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

theorem image_column (A L : PTm n) {B W m idx s k j : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx s k) (hj : Γ ⊢[PRAAx] lt j s) :
    let V := subMat B zero zero m s
    Γ ⊢[PRAAx] matEq (colVec (matMul A V L m s) L j)
      (colVec (matMul A W L m k) L (cell idx zero j)) L one := by
  intro V
  have pick := selected_at sel hj
  have col := pick.andE₂
  ipra_rw [zero_add j] at col using [subst_matEq,subst_colVec]
  have same := colVec_eq_subMat_colVec (B := B) (Γ := Γ) (matEq_refl _ m s) hj
  exact matEq_trans (matEq_symm (column_mul A V L m s j hj))
    (matEq_trans (matMul_congr_right A L m one (matEq_trans (matEq_symm same) col))
      (column_mul A W L m k _ pick.andE₁))

theorem image_match (A L : PTm n) {B W m idx s k : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx s k) :
    let V := subMat B zero zero m s
    Γ ⊢[PRAAx] absorbIdxMatch (matMul A V L m s) (matMul A W L m k) L zero idx s k := by
  dsimp only
  unfold absorbIdxMatch
  ipra_enter [hj] with [sel] using
    [subst_absorbIdxMatch,subst_matEq,subst_cell,subst_colVec,subst_matMul,subst_subMat]
  refine .andI (selected_at sel hj).andE₁ ?_
  ipra_rw [zero_add] using [subst_matEq,subst_colVec]
  exact image_column _ _ sel hj

theorem selected_image_cap (G A L : PTm n) {B W m idx s k a : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx s k)
    (cap : Γ ⊢[PRAAx] columnCap G (matMul A W L m k) L k a) :
    Γ ⊢[PRAAx] columnCap G (matMul A (subMat B zero zero m s) L m s) L s a := by
  unfold columnCap
  ipra_enter [hj] with [sel,cap] using
    [subst_absorbIdxMatch,subst_columnCap,subst_rationalLE,subst_quadForm,subst_colVec,subst_matMul,subst_subMat]
  ipra_scope j sh Δ shifting [A,L]
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm (image_column A' L' sel hj)))
    (column_cap_at cap (selected_at sel hj).andE₁)

theorem fixed_selected_image (E A L : PTm n) {B W m idx s k : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx s k)
    (fix : Γ ⊢[PRAAx] matEq (matMul E (matMul A W L m k) L L k) (matMul A W L m k) L k) :
    let X := matMul A (subMat B zero zero m s) L m s
    Γ ⊢[PRAAx] matEq (matMul E X L L s) X L s :=
  fixes_pivots fix (image_match A L sel)

#print axioms selected_image_cap
#print axioms fixed_selected_image

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
