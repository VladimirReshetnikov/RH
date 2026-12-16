import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Multiplication by the selected columns of the identity matrix -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch colVec subst_colVec colVec_at)
open RationalSelectedColumns (selected_at)
open private product_column from IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selector : PTm 3 :=
  cell (identityMat (sndT (var 2))) (var 0) (cell (fstT (var 2)) zero (var 1))

/-- Column j is the unit vector at the index recorded in column j of idx. -/
def selectionMap (idx k r : PTm n) := table selector k r (pairT idx k)

ipra_subst selectionMap [subst_table,subst_pairT]

theorem selection_at (idx k r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (selectionMap idx k r) i j ≐ cell (identityMat k) i (cell idx zero j) := by
  refine (table_lookup selector k r (pairT idx k) i j hi hj).eqTrans ?_
  simp only [selector,subst_cell,subst_identityMat,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,PTm.subst_zero]
  ipra_rw [fst_pair idx k,snd_pair idx k] using [subst_cell,subst_identityMat]

theorem selection_column (idx k r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] matEq (colVec (selectionMap idx k r) k j)
      (colVec (identityMat k) k (cell idx zero j)) k one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [hj] using [subst_selectionMap,subst_identityMat,subst_colVec,
    subst_cell,subst_rationalEq]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  apply rationalEq_of_eq
  exact (colVec_at _ _ _ _ hi).eqTrans ((selection_at _ _ _ _ _ hi hj).eqTrans
    (colVec_at _ _ _ _ hi).eqSymm)

private theorem selection_entry {B W m idx r k i j : PTm n}
    (h : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx r k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul W (selectionMap idx k r) m k r) i j) (cell B i j) := by
  have pick := selected_at h hj
  have chosen := pick.andE₂
  ipra_rw [zero_add j] at chosen using [subst_matEq,subst_colVec]
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have mid := matEq_at (matMul_congr_right W m k one (selection_column idx k r j hj)) hi hz
  have last := rationalEq_congr (colVec_at _ _ _ _ hi) (colVec_at _ _ _ _ hi)
    (matEq_at chosen hi hz)
  exact rationalEq_trans (product_column W _ m k r i j hi hj)
    (rationalEq_trans mid (rationalEq_trans
      (rationalEq_symm (product_column W (identityMat k) m k k i _ hi pick.andE₁))
      (rationalEq_trans (matEq_at (matMul_id_right W m k) hi pick.andE₁) (rationalEq_symm last))))

theorem selection_map (B W m idx r k : PTm n)
    (h : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx r k) :
    Γ ⊢[PRAAx] matEq (matMul W (selectionMap idx k r) m k r) B m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_absorbIdxMatch,subst_matMul,subst_selectionMap,
    subst_cell,subst_rationalEq]
  exact selection_entry h hi hj

#print axioms selection_map

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
