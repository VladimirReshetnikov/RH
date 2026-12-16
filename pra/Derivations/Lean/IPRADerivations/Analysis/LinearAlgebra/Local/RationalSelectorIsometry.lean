import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectorIntegral

/-! # Orthonormality of the selected coordinate columns

For a selection of unit vectors admitting a left inverse, equal indices
give equal columns of the identity. This determines the Gram matrix
without any assumption about the order of the indices. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch)
open RationalSelectedColumns (selected_at)
open RationalSymmetricFactorization (symmetric positivePivots)
open private product_column from IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {idx r m i j A B W L b : PTm n}

theorem product_selection_at (A b : PTm n) (hi : Γ ⊢[PRAAx] lt i b)
    (hj : Γ ⊢[PRAAx] lt j r) (pick : Γ ⊢[PRAAx] lt (cell idx zero j) m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (selectionMap idx m r) b m r) i j)
      (cell A i (cell idx zero j)) := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have mid := matEq_at (matMul_congr_right A b m one (selection_column idx m r j hj)) hi hz
  exact rationalEq_trans (product_column A _ b m r i j hi hj)
    (rationalEq_trans mid (rationalEq_trans
      (rationalEq_symm (product_column A (identityMat m) b m m i _ hi pick))
      (matEq_at (matMul_id_right A b m) hi pick)))

private theorem gram_entry
    (inv : Γ ⊢[PRAAx] matEq (matMul L (selectionMap idx m r) r m r) (identityMat r) r r)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r)
    (pi : Γ ⊢[PRAAx] lt (cell idx zero i) m) (pj : Γ ⊢[PRAAx] lt (cell idx zero j) m) :
    Γ ⊢[PRAAx] rationalEq (cell (identityMat m) (cell idx zero j) (cell idx zero i))
      (cell (identityMat r) i j) := by
  ipra_rcases eq_or_ne (cell idx zero j) (cell idx zero i) as eq | ne with [inv,hi,hj,pi,pj]
  · have diag := (identityMat_diag m _ _ pj pi eq).eqTrans
      (identityMat_diag r i i hi hi (.eqRefl _)).eqSymm
    have left := rationalEq_trans (rationalEq_symm (matEq_at inv hi hi))
      (product_selection_at L r hi hi pi)
    have right := rationalEq_trans (rationalEq_symm (product_selection_at L r hi hj pj))
      (matEq_at inv hi hj)
    exact rationalEq_trans (rationalEq_of_eq diag) (rationalEq_trans left
      (rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) eq.eqSymm)) right))
  refine rationalEq_of_eq ((identityMat_off m _ _ pj pi ne).eqTrans (identityMat_off r i j hi hj ?_).eqSymm)
  refine .impI (ne.wk.impE ?_)
  exact cell_congr (.eqRefl idx) (.eqRefl zero) Prf.hyp0.eqSymm

theorem selection_isometry (sel : Γ ⊢[PRAAx] absorbIdxMatch B W b zero idx r m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L (selectionMap idx m r) r m r) (identityMat r) r r) :
    let J := selectionMap idx m r
    Γ ⊢[PRAAx] matEq (matMul (transpose J m r) J r m r) (identityMat r) r r := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [sel,inv] using [subst_absorbIdxMatch,subst_matEq,subst_matMul,
    subst_identityMat,subst_transpose,subst_selectionMap,subst_cell,subst_rationalEq]
  ipra_scope [i,j] sh Δ shifting [idx,m,r]
  have pi := (selected_at sel hi).andE₁
  have pj := (selected_at sel hj).andE₁
  refine rationalEq_trans (product_selection_at _ _ hi hj pj) ?_
  have entry := (transpose_lookup (selectionMap idx' m' r') m' r' _ _ hi pj).eqTrans (selection_at idx' m' r' _ _ pj hi)
  exact rationalEq_trans (rationalEq_of_eq entry) (gram_entry inv hi hj pi pj)

theorem isometry (G W b m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b) :
    let r := selectedRank G W b m
    let J := columnSelector G W b m r
    Γ ⊢[PRAAx] matEq (matMul (transpose J m r) J r m r) (identityMat r) r r := by
  intro r J
  have fac := selected_factorization G W b m sg pg
  have inv := matEq_trans (matMul_assoc (reader G W b m r) W J r b m r)
    (matEq_trans (matMul_congr_right _ r b r fac.andE₁) fac.andE₂.andE₂)
  exact selection_isometry (select_prefix G W b m r sg pg (le_refl _)).andE₂ inv

#print axioms isometry

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
