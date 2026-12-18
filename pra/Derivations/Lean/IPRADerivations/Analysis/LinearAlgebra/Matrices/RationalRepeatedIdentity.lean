import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredGrid

/-! # A row of repeated identity blocks -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (hcatMat subst_hcatMat hcatMat_left hcatMat_right)
open private ipra_add_monus_lt from IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
open RationalBlockTriangular (transpose_identityMat)
open RationalDeterminantOrder (allOnes)
open private ones_at from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
open RationalDivision (multiply_one_left rationalEq_of_eq rationalEq_trans rationalEq_symm
  rationalEq_recode rationalEq_refl)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt matKron_id
  matMul_matKron transpose_matKron matKron_scale_left matKron_congr_matEq)
open private succ_pred_of_lt from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalRowSampling (ones subst_ones)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j d s : PTm n}

def row (s d : PTm n) := matKron (ones s) (identityMat d) one s d d

ipra_subst row [subst_matKron,subst_ones,subst_identityMat]

theorem row_norm (s d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (row s d) (transpose (row s d) d (s*d)) d (s*d) d)
      (scaleMat (natCode s) (identityMat d) d d) d d := by
  have h : Γ ⊢[PRAAx] matEq (matMul (row s d) (transpose (row s d) (one*d) (s*d))
      (one*d) (s*d) (one*d)) (scaleMat (natCode s) (identityMat (one*d)) (one*d) (one*d))
      (one*d) (one*d) := by
    refine matEq_trans (matMul_congr_right _ _ _ _ (transpose_matKron _ _ _ _ _ _)) ?_
    refine matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) ?_
    have id := matEq_trans (matMul_id_left (Γ := Γ) (transpose (identityMat d) d d) d d)
      (transpose_identityMat d)
    exact matEq_trans (matKron_congr_matEq (ones_gram s) id)
      (matEq_trans (matKron_scale_left _ _ _ _ _ _ _)
        (scaleMat_congr_matEq (rationalEq_refl _) (matKron_id one d)))
  ipra_rw [one_mul d] at h using [subst_matEq,subst_matMul,subst_transpose,subst_scaleMat,subst_identityMat]
  exact h

theorem row_gram (s d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (row s d) d (s*d)) (row s d) (s*d) d (s*d))
      (matKron (allOnes s) (identityMat d) s s d d) (s*d) (s*d) := by
  have h := matEq_trans (matMul_congr_left (Γ := Γ) (row s d) (s*d) (one*d) (s*d)
      (transpose_matKron (ones s) (identityMat d) one s d d))
    (matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq
      (matEq_refl _ _ _) (matEq_trans (matMul_id_right _ _ _) (transpose_identityMat d))))
  ipra_rw [one_mul d] at h using [subst_matEq,subst_matMul,subst_transpose]
  exact h

private theorem rem_small (hi : Γ ⊢[PRAAx] lt i d) : Γ ⊢[PRAAx] rem i d ≐ i :=
  (div_mod_unique_at (q := zero) (succ_pred_of_lt hi) (by ipra_ring) hi).andE₂

theorem row_at (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j (s*d)) :
    Γ ⊢[PRAAx] rationalEq (cell (row s d) i j) (cell (identityMat d) i (rem j d)) := by
  have hi' := lt_congr (.eqRefl _) (one_mul d).eqSymm hi
  have h := (matKron_at (ones s) (identityMat d) one s d d i j hi' hj).eqTrans
    ((RationalAlgebra.multiply_congr (ones_at (kron_quo_lt hi') (kron_quo_lt hj))
      (cell_congr (.eqRefl _) (rem_small hi) (.eqRefl _))).eqTrans (multiply_one_left _))
  exact rationalEq_trans (rationalEq_of_eq h) (rationalEq_recode _)

private theorem extended_cell (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j (d+s*d)) :
    Γ ⊢[PRAAx] rationalEq (cell (hcatMat (identityMat d) (row s d) d d (s*d)) i j)
      (cell (row (succ s) d) i j) := by
  refine rationalEq_trans ?_ (rationalEq_symm (row_at hi (lt_congr (.eqRefl _) (by ipra_ring) hj)))
  ipra_cases lt_or_le j d as [small,big] with [hi,hj]
  · exact rationalEq_of_eq ((hcatMat_left _ _ _ _ _ _ _ hi small).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) (rem_small small).eqSymm))
  · have e : le d j :: Γ ⊢[PRAAx] j ≐ monus j d + d*one := by
      ipra_lc natEq (eq_add_of_le big)
    have shift := (congrAp2 remF e (.eqRefl d)).eqTrans
      (Division.div_mod_add_mul (succ_pred_of_lt hi)).andE₂
    exact rationalEq_trans (rationalEq_of_eq (hcatMat_right _ _ _ _ _ _ _ hi big hj))
      (rationalEq_trans (row_at hi (ipra_add_monus_lt big hj))
        (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) shift.eqSymm)))

theorem extended_row (s d : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (identityMat d) (row s d) d d (s*d)) (row (succ s) d) d (d+s*d) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_hcatMat,subst_row,subst_identityMat]
  exact extended_cell hi hj

#print axioms row_norm
#print axioms row_gram
#print axioms row_at
#print axioms extended_row

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
