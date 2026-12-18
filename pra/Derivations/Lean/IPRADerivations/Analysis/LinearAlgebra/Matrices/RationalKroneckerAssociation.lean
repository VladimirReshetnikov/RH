import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-! # Reassociation of Kronecker products with two square factors

Grouping the two inner coordinates does not change the lexicographic
order of rows or columns. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalBlockSchur (blk subst_blk matEq_of_blk blk_congr_matEq blk_matKron blk_scaleMat)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_scaleMat scaleMat_congr_matEq)
open RationalLocalJacobi (subMat_subMat subMat_congr)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k u i j a b : PTm n}

private theorem offset (h : PTm n) (ha : Γ ⊢[PRAAx] lt a u) :
    Γ ⊢[PRAAx] le (a*h+h) (u*h) :=
  le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right h ha)

theorem block_of_block (X h i j : PTm n) (ha : Γ ⊢[PRAAx] lt a u) (hb : Γ ⊢[PRAAx] lt b u) :
    Γ ⊢[PRAAx] matEq (blk (blk X i j (u*h)) a b h) (blk X (i*u+a) (j*u+b) h) h h := by
  refine matEq_trans (subMat_subMat _ _ _ _ _ _ _ _ _ (offset h ha) (offset h hb)) ?_
  exact matEq_of_eq (subMat_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) (.eqRefl _) (.eqRefl _))

theorem matKron_read_pair (A B u v : PTm n) {c d : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hc : Γ ⊢[PRAAx] lt c u) (hd : Γ ⊢[PRAAx] lt d v) :
    Γ ⊢[PRAAx] cell (matKron A B m k u v) (i*u+c) (j*v+d) ≐
      RationalArithmetic.multiply (cell A i j) (cell B c d) :=
  (cell_congr (.eqRefl _) (congrAdd (mul_comm _ _) (.eqRefl _))
    (congrAdd (mul_comm _ _) (.eqRefl _))).eqTrans (matKron_read _ _ _ _ _ _ _ _ _ _ hi hc hj hd)

private theorem nested (A B C h : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (ha : Γ ⊢[PRAAx] lt a u) (hb : Γ ⊢[PRAAx] lt b u) :
    Γ ⊢[PRAAx] matEq
      (blk (blk (matKron (matKron A B m k u u) C (m*u) (k*u) h h) i j (u*h)) a b h)
      (blk (blk (matKron A (matKron B C u u h h) m k (u*h) (u*h)) i j (u*h)) a b h) h h := by
  refine matEq_trans (block_of_block _ _ _ _ ha hb)
    (matEq_trans (blk_matKron _ _ _ _ _ _ _ (Order.mul_add_lt_mul hi ha) (Order.mul_add_lt_mul hj hb)) ?_)
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (matKron_read_pair _ _ _ _ hi hj ha hb))
    (matEq_refl _ _ _)) (matEq_symm ?_)
  refine matEq_trans (blk_congr_matEq (blk_matKron _ _ _ _ _ _ _ hi hj) ha hb)
    (matEq_trans (blk_scaleMat _ _ _ _ _ _ _ ha hb) ?_)
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (blk_matKron _ _ _ _ _ _ _ ha hb))
    (scaleMat_scaleMat _ _ _ _ _)

theorem matKron_assoc (A B C m k u h : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (matKron A B m k u u) C (m*u) (k*u) h h)
      (matKron A (matKron B C u u h h) m k (u*h) (u*h)) ((m*u)*h) ((k*u)*h) := by
  refine matEq_congr (.eqRefl _) (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_assoc _ _ _).eqSymm ?_
  apply matEq_of_blk
  ipra_enter [hi,hj] using [subst_matEq,subst_blk,subst_matKron]
  apply matEq_of_blk
  ipra_enter [ha,hb] with [hi,hj] using [subst_matEq,subst_blk,subst_matKron]
  exact nested _ _ _ _ hi hj ha hb

#print axioms matKron_assoc

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct
