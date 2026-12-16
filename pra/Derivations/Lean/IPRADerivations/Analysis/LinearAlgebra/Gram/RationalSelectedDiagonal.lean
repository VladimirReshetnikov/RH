import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDeterminantOrder

/-! # Diagonal bounds on selected test vectors

The Gram matrix of coordinate columns reads the corresponding entries
of the original form. This transfers individual norm bounds even when
the test vectors are not mutually orthogonal. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalLE)
open RationalBorderScale (border subst_border)
open RationalDeterminantOrder (diagLe diagLe_at subst_diagLe)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalExceptionalImage (selector)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectionMap subst_selectionMap product_selection_at select_prefix)
open RationalIntegralProjection (rank)
open RationalLiftChainExchange (metricGram_right_factor)
open RationalLocalInversion (scaleMat_at)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalSelectedColumns (selected_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B W idx H E b e q N m i j : PTm n}

theorem selection_gram_at (G : PTm n)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q)
    (pi : Γ ⊢[PRAAx] lt (cell idx zero i) e) (pj : Γ ⊢[PRAAx] lt (cell idx zero j) e) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram G (selectionMap idx e q) e q) i j)
      (cell G (cell idx zero i) (cell idx zero j)) := by
  let J := selectionMap idx e q
  let U := matMul (transpose J e q) G q e e
  have adj := matEq_trans (transpose_matMul (Γ := Γ) (transpose J e q) G q e e)
    (matMul_congr_right _ e e q (transpose_transpose J e q))
  refine rationalEq_trans (product_selection_at U q hi hj pj) ?_
  refine rationalEq_trans (rationalEq_of_eq (transpose_lookup U q e _ _ pj hi).eqSymm) ?_
  refine rationalEq_trans (matEq_at adj pj hi) ?_
  exact rationalEq_trans (product_selection_at (transpose G e e) e pj hi pi)
    (rationalEq_of_eq (transpose_lookup G e e _ _ pj pi))

theorem border_diagonal (N : PTm n) (hi : Γ ⊢[PRAAx] lt i e) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (border N e) i i ≐ cell (border N q) j j := by
  have eq := (identityMat_diag e i i hi hi (.eqRefl _)).eqTrans
    (identityMat_diag q j j hj hj (.eqRefl _)).eqSymm
  exact (scaleMat_at (natCode N) _ _ _ _ _ hi hi).eqTrans
    ((multiply_congr (.eqRefl _) eq).eqTrans (scaleMat_at _ _ _ _ _ _ hj hj).eqSymm)

private theorem selection_diagonal_at (H E b N : PTm n)
    (cap : Γ ⊢[PRAAx] diagLe (metricGram H E b e) (border N e) e)
    (hi : Γ ⊢[PRAAx] lt i q) (pi : Γ ⊢[PRAAx] lt (cell idx zero i) e) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (cell (metricGram H (matMul E (selectionMap idx e q) b e q) b q) i i)
      (cell (border N q) i i) := by
  have fac := matEq_at (metricGram_right_factor H E (selectionMap idx e q) b e q) hi hi
  have eq := rationalEq_trans fac (selection_gram_at _ hi hi pi pi)
  exact rationalLE_of_rationalEq (rationalEq_symm eq) (rationalEq_of_eq (border_diagonal N pi hi))
    (diagLe_at cap pi)

theorem selection_diagonal (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx q e)
    (cap : Γ ⊢[PRAAx] diagLe (metricGram H E b e) (border N e) e) :
    Γ ⊢[PRAAx] diagLe (metricGram H (matMul E (selectionMap idx e q) b e q) b q) (border N q) q := by
  unfold diagLe
  ipra_enter [hi] with [sel,cap] using [subst_absorbIdxMatch,subst_diagLe,subst_rationalLE,
    subst_cell,subst_metricGram,subst_matMul,subst_selectionMap,subst_border]
  exact selection_diagonal_at _ _ _ _ cap hi (selected_at sel hi).andE₁

theorem select_diagonal (h : Γ ⊢[PRAAx] rank (transpose A e q) q e ≐ q)
    (cap : Γ ⊢[PRAAx] diagLe (metricGram H E b e) (border N e) e) :
    Γ ⊢[PRAAx] diagLe (metricGram H (matMul E (selector A e q) b e q) b q) (border N q) q := by
  have enough := le_congr (.eqRefl q) h.eqSymm (le_refl q)
  exact selection_diagonal
    (select_prefix _ (transpose A e q) _ e q (sym q) (pivots q) enough).andE₂ cap

#print axioms selection_gram_at
#print axioms select_diagonal

end LeanProofs.IPRA.Analysis.RationalSelectedTests
