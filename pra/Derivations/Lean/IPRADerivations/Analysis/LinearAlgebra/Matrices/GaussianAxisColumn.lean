import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSimpleEigenvalue

/-! # A coordinate vector reads a column of a rectangular matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSimpleEigenvalue

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMatrixColumn (column at_row product)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianTranslatedNonconstant (recode recode_eq)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at canonicalCells canonical_at rightMap_id_right_at)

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

#print axioms identity_column
#print axioms apply_axis
#print axioms apply_axis_canonical

end LeanProofs.IPRA.Analysis.GaussianSimpleEigenvalue
