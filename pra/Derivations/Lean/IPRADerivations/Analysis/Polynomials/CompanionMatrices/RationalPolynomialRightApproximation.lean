import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightProductError
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialRightAction

/-! # Error after a constant right action on a polynomial matrix

Evaluate the transformed polynomials at the same point. The required
input precision depends only on the dimensions and the constant factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowIndependence (transpose subst_transpose)
open TerminalLiftResidual (productPrecision subst_productPrecision productPrecision_pos right_product_close_ext)
open TerminalRowGramVariation (entriesClose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightPrecision (B k s D : PTm n) := productPrecision (transpose B k s) s k D

ipra_subst rightPrecision [subst_productPrecision,subst_transpose]

theorem rightPrecision_pos (B k s : PTm n) {D : PTm n} (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (rightPrecision B k s D) :=
  productPrecision_pos _ _ _ hd

theorem right_error (A B r k s m z X D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] integerRect B k s)
    (near : Γ ⊢[PRAAx] entriesClose (matrixAt A r k m z) X r k one (rightPrecision B k s D)) :
    Γ ⊢[PRAAx] entriesClose (matrixAt (rightAction A B r k s m) r s m z)
      (rightMap X B r k s) r s one D := by
  refine right_product_close_ext B hd near ?_
  unfold SpreadMatrixTrace.same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hm,hB] using [subst_cell,subst_matrixAt,subst_rightAction,
    subst_integerRect,subst_rightMap]
  exact rightAction_cell _ _ _ _ _ _ _ _ _ hm hB hi hj

#print axioms subst_rightPrecision
#print axioms rightPrecision_pos
#print axioms right_error

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
