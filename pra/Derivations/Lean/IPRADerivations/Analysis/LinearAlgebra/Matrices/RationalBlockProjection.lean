import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockBases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPivotLeft

/-! # Projections onto consecutive blocks of a rational matrix

The row and column selectors are slices of the identity. Acting on both
sides reads one block. For a block sum of square bases, projecting a row
or including a column commutes with the corresponding individual basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat subMat_at subst_blockDiagMat
  blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br_shift)
open RationalBlockRank (rowSelector subst_rowSelector selector subst_selector row_block
  selected_block column)
open RationalBlockSchur (blk subst_blk blk_at matEq_of_blk blk_identityMat_diag blk_identityMat_off)
open RationalBlockTriangular (transpose_identityMat zeroMat subst_zeroMat zeroMat_at
  matMul_zero_left matMul_zero_right)
open RationalDivision (rationalEq_of_eq)
open RationalFullRankSolver (blockBases subst_blockBases blockBases_succ)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open private ipra_lt_mul_add from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
open private ipra_add_lt_add_left from IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {u v N m i j a b : PTm n}

private theorem transpose_cell {x y : PTm n} (hi : Γ ⊢[PRAAx] lt i N)
    (hx : Γ ⊢[PRAAx] lt x (N*m)) (hy : Γ ⊢[PRAAx] lt y m) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq
      (cell (transpose (rowSelector N m i) m (N*m)) x y) (cell (selector N m i) x y) := by
  let I := identityMat (N*m)
  have left := (transpose_lookup (rowSelector N m i) m (N*m) x y hx hy).eqTrans
    ((subMat_at I (i*m) zero m (N*m) y x hy hx).eqTrans
      (cell_congr (.eqRefl I) (.eqRefl _) (zero_add x)))
  have right := (subMat_at I zero (i*m) (N*m) m x y hx hy).eqTrans
    (cell_congr (.eqRefl I) (zero_add x) (.eqRefl _))
  have h := ipra_lt_mul_add hi hy
  have tr := transpose_lookup I (N*m) (N*m) x (i*m+y) hx h
  exact RationalDivision.rationalEq_trans (rationalEq_of_eq (left.eqTrans tr.eqSymm))
    (RationalDivision.rationalEq_trans (matEq_at (transpose_identityMat _) hx h)
      (rationalEq_of_eq right.eqSymm))

theorem transpose_row (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (transpose (rowSelector N m i) m (N*m)) (selector N m i) (N*m) m := by
  unfold matEq matEqRow
  ipra_enter [ha,hb] with [hi] using [subst_rationalEq,subst_cell,subst_rowSelector,subst_selector,
    subst_transpose]
  exact transpose_cell hi ha hb

theorem project_block (X m : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (rowSelector u m i) X m (u*m) (v*m)) (selector v m j) m (v*m) m)
      (blk X i j m) m m := by
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (row_block _ m hi) ?_)
  unfold blk
  ipra_rw [zero_mul m] using [subst_matEq,subst_subMat]
  exact selected_block X m hi hj

theorem selector_product (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (rowSelector N m i) (selector N m j) m (N*m) m)
      (blk (identityMat (N*m)) i j m) m m :=
  matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm (matMul_id_right _ _ _)))
    (project_block _ m hi hj)

private theorem diagonal_cell (F : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (blockBases F m N) (i*m+a) (i*m+b) ≐ cell (entry F i) a b := by
  suffices h : Γ ⊢[PRAAx] lt i N ⟶
      cell (blockBases F m N) (i*m+a) (i*m+b) ≐ cell (entry F i) a b from h.impE hi
  ipra_induct N using [subst_blockBases,subst_cell,subst_entry]
  · exact .impI (lt_zero_absurd _ Prf.hyp0)
  · ipra_step [ih] with [ha,hb] using [subst_blockBases,subst_cell,subst_entry]
    ipra_enter [h] with [ih,ha,hb]
    ipra_rw [blockBases_succ] using [subst_cell]
    ipra_cases lt_succ_cases h as [lt,eq] with [ih,ha,hb]
    · exact (blockDiagMat_tl _ _ _ _ _ _ (ipra_lt_mul_add lt ha)
        (ipra_lt_mul_add lt hb)).eqTrans (ih.impE lt)
    · ipra_rw [eq] using [subst_cell,subst_entry]
      exact blockDiagMat_br_shift _ _ _ _ _ _ ha hb

private theorem off_cell (F : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) (ne : Γ ⊢[PRAAx] neg (i ≐ j))
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (blockBases F m N) (i*m+a) (j*m+b) ≐ scalarZero := by
  suffices h : Γ ⊢[PRAAx] lt i N ⟶ lt j N ⟶
      cell (blockBases F m N) (i*m+a) (j*m+b) ≐ scalarZero from (h.impE hi).impE hj
  ipra_induct N using [subst_blockBases,subst_cell,subst_scalarZero]
  · exact .impI (lt_zero_absurd _ Prf.hyp0)
  · ipra_step [ih] with [ne,ha,hb] using [subst_blockBases,subst_cell,subst_scalarZero]
    ipra_enter [x,y] with [ih,ne,ha,hb]
    ipra_rw [blockBases_succ] using [subst_cell]
    ipra_cases lt_succ_cases x as [li,ei] with [ih,y,ne,ha,hb]
    · ipra_cases lt_succ_cases y as [lj,ej] with [ih,li,ha,hb]
      · exact (blockDiagMat_tl _ _ _ _ _ _ (ipra_lt_mul_add li ha)
          (ipra_lt_mul_add lj hb)).eqTrans ((ih.impE li).impE lj)
      · ipra_rw [ej] using [subst_cell]
        exact blockDiagMat_tr _ _ _ _ _ _ (ipra_lt_mul_add li ha) (le_add_right _ _)
          (ipra_add_lt_add_left _ hb)
    · ipra_cases lt_succ_cases y as [lj,ej] with [ei,ne,ha,hb]
      · ipra_rw [ei] using [subst_cell]
        exact blockDiagMat_bl _ _ _ _ _ _ (le_add_right _ _) (ipra_add_lt_add_left _ ha)
          (ipra_lt_mul_add lj hb)
      · exact .botE _ (ne.impE (ei.eqTrans ej.eqSymm))

theorem diagonal (F m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (blk (blockBases F m N) i i m) (entry F i) m m := by
  unfold matEq matEqRow
  ipra_enter [ha,hb] with [hi] using [subst_rationalEq,subst_cell,subst_blk,subst_blockBases,subst_entry]
  exact rationalEq_of_eq ((blk_at _ _ _ _ _ _ ha hb).eqTrans (diagonal_cell _ hi ha hb))

theorem off_diagonal (F m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] matEq (blk (blockBases F m N) i j m) (zeroMat m m) m m := by
  unfold matEq matEqRow
  ipra_enter [ha,hb] with [hi,hj,ne] using [subst_rationalEq,subst_cell,subst_blk,
    subst_blockBases,subst_zeroMat]
  exact rationalEq_of_eq ((blk_at _ _ _ _ _ _ ha hb).eqTrans
    ((off_cell _ hi hj ne ha hb).eqTrans (zeroMat_at _ _ _ _ ha hb).eqSymm))

theorem selector_diag (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (rowSelector N m i) (selector N m i) m (N*m) m)
      (identityMat m) m m :=
  matEq_trans (selector_product m hi hi) (blk_identityMat_diag N m i i hi (.eqRefl i))

theorem selector_off (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] matEq (matMul (rowSelector N m i) (selector N m j) m (N*m) m)
      (zeroMat m m) m m :=
  matEq_trans (selector_product m hi hj) (blk_identityMat_off N m i j hi hj ne)

private theorem row_at (F m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (rowSelector N m i) (blockBases F m N) m (N*m) (N*m)) (selector N m j) m (N*m) m)
      (matMul (matMul (entry F i) (rowSelector N m i) m m (N*m)) (selector N m j) m (N*m) m) m m := by
  refine matEq_trans (project_block _ m hi hj) (matEq_symm (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_))
  ipra_cases eq_or_ne i j as [eq,ne] with [hi,hj]
  · ipra_rw [← eq] using [subst_matEq,subst_matMul,subst_selector,subst_blk]
    exact matEq_trans (matMul_congr_right _ _ _ _ (selector_diag m hi))
      (matEq_trans (matMul_id_right _ _ _) (matEq_symm (diagonal F m hi)))
  exact matEq_trans (matMul_congr_right _ _ _ _ (selector_off m hi hj ne))
    (matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm (off_diagonal F m hi hj ne)))

theorem project_rows (F m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (rowSelector N m i) (blockBases F m N) m (N*m) (N*m))
      (matMul (entry F i) (rowSelector N m i) m m (N*m)) m (N*m) := by
  refine matEq_congr (.eqRefl _) (.eqRefl _) (one_mul m) (.eqRefl _) ?_
  apply RationalBlockRank.matEq_of_selectors
  unfold RationalBlockRank.onSelectors
  ipra_enter [hj] with [hi] using [subst_matEq,subst_matMul,subst_selector,subst_rowSelector,
    subst_blockBases,subst_entry]
  ipra_rw [one_mul] using [subst_matEq,subst_matMul]
  exact row_at _ _ hi hj

private theorem col_at (F m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (matMul (blockBases F m N) (selector N m j) (N*m) (N*m) m) i zero m)
      (blk (matMul (selector N m j) (entry F j) (N*m) m m) i zero m) m m := by
  refine matEq_trans (matEq_symm (row_block _ m hi)) (matEq_trans
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matEq_trans (project_block _ m hi hj) ?_))
  refine matEq_symm (matEq_trans (matEq_symm (row_block _ m hi))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_))
  ipra_cases eq_or_ne i j as [eq,ne] with [hi,hj]
  · ipra_rw [eq] using [subst_matEq,subst_matMul,subst_rowSelector,subst_blk]
    exact matEq_trans (matMul_congr_left _ _ _ _ (selector_diag m hj))
      (matEq_trans (matMul_id_left _ _ _) (matEq_symm (diagonal F m hj)))
  exact matEq_trans (matMul_congr_left _ _ _ _ (selector_off m hi hj ne))
    (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (off_diagonal F m hi hj ne)))

theorem project_cols (F m : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (blockBases F m N) (selector N m j) (N*m) (N*m) m)
      (matMul (selector N m j) (entry F j) (N*m) m m) (N*m) m := by
  refine matEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul m) ?_
  apply matEq_of_blk
  ipra_enter [hi,hz] with [hj] using [subst_matEq,subst_matMul,subst_selector,subst_blk,
    subst_blockBases,subst_entry]
  ipra_rw [lt_one_eq_zero hz] using [subst_matEq,subst_blk]
  exact col_at _ _ hi hj

#print axioms transpose_row
#print axioms project_block
#print axioms project_rows
#print axioms project_cols

end LeanProofs.IPRA.Analysis.RationalBlockProjection
