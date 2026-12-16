import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Integrality of a column selector

Every recorded index is in range, so each selector entry is read
directly from an integral identity matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect integer_at integer_identity)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch)
open RationalSelectedColumns (selected_at)
open RationalSupMetric (subst_denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_selectionMap {B W m idx r k : PTm n}
    (h : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx r k) :
    Γ ⊢[PRAAx] integerRect (selectionMap idx k r) k r := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [h] using [subst_absorbIdxMatch,subst_selectionMap,subst_cell,subst_denominatorOf]
  have pick := (selected_at h hj).andE₁
  exact (denominatorOf_congr (selection_at _ _ _ _ _ hi hj)).eqTrans
    (integer_at (integer_identity _) hi pick)

theorem integer_selection (G W m k : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] integerRect (columnSelector G W m k (selectedRank G W m k)) k (selectedRank G W m k) :=
  integer_selectionMap (select_prefix G W m k _ sg pg (le_refl _)).andE₂

#print axioms integer_selectionMap
#print axioms integer_selection

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
