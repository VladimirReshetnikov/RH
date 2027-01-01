import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSimpleEigenvalue

/-! # A coordinate vector reads a row or column of a rectangular matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSimpleEigenvalue

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMatrixColumn (column at_row product)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr)
open GaussianRationalRightMapRank (rightMap)
open GaussianTranslatedNonconstant (recode recode_eq)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at canonicalCells canonical_at
  rightMap_id_right_at adjoint_canonical)
open SpreadMatrixTrace (read)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint adjoint_at conjugate_product involution)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V j m i r B : PTm n}

theorem identity_column (h : Γ ⊢[PRAAx] axis V m j) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] column (matId m) j V m := by
  unfold column
  ipra_enter [hi] with [h,hj] using [subst_cell,subst_matId,subst_axis]
  exact (matId_at _ _ _ hi hj).eqTrans (axis_at h hi).eqSymm

theorem apply_axis (B : PTm n) (h : Γ ⊢[PRAAx] axis V m j)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rightMap B V r m one) i zero ≐ recode (cell B i j) :=
  (at_row (product B r hj (identity_column h hj)) hi).eqSymm.eqTrans
    (rightMap_id_right_at _ _ _ _ _ hi hj)

theorem apply_axis_canonical (hb : Γ ⊢[PRAAx] canonicalCells B r m)
    (h : Γ ⊢[PRAAx] axis V m j) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rightMap B V r m one) i zero ≐ cell B i j :=
  (apply_axis _ h hi hj).eqTrans (recode_eq _ (canonical_at hb hi hj))

theorem axis_row (B : PTm n) (h : Γ ⊢[PRAAx] axis V m i)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rightMap (adjoint V m one) B one m r) zero j ≐ recode (cell B i j) := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact ipra_chain [← read (absorb _ _ _ _ _) hz hj,
    ← conjugate_product (adjoint B m r) V r m one j zero hj hz,
    point_congr (apply_axis_canonical (adjoint_canonical _ _ _) h hj hi),
    point_congr (adjoint_at _ _ _ _ _ hi hj),involution _]

theorem axis_row_canonical (hb : Γ ⊢[PRAAx] canonicalCells B m r)
    (h : Γ ⊢[PRAAx] axis V m i) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rightMap (adjoint V m one) B one m r) zero j ≐ cell B i j :=
  (axis_row _ h hi hj).eqTrans (recode_eq _ (canonical_at hb hi hj))

#print axioms axis_row
#print axioms axis_row_canonical
#print axioms identity_column
#print axioms apply_axis
#print axioms apply_axis_canonical

end LeanProofs.IPRA.Analysis.GaussianSimpleEigenvalue
