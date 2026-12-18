import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProjection

/-! # A direct sum of identity matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open RationalBlockSchur (blk subst_blk matEq_of_blk blk_identityMat_diag blk_identityMat_off)
open RationalFullRankSolver (blockBases subst_blockBases)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m N i j : PTm n}

private theorem zero_index {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (le_of_add_le_add_right (c := one)
    (le_congr ((add_succ a zero).eqTrans (congrSucc (add_zero a))).eqSymm (zero_add one).eqSymm h)) (zero_le a)

theorem singleton_identity (h : Γ ⊢[PRAAx] rationalEq (cell F zero zero) scalarOne) :
    Γ ⊢[PRAAx] matEq F (identityMat one) one one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rationalEq,subst_identityMat]
  ipra_rw [zero_index hi,zero_index hj] using [subst_cell,subst_rationalEq]
  ipra_rw [identityMat_diag one zero zero (le_refl _) (le_refl _) (.eqRefl _)] using [subst_rationalEq]
  exact h

private theorem repeat_id (h : Γ ⊢[PRAAx] matEq F (identityMat m) m m)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let G := sequence (var 1) N F
    Γ ⊢[PRAAx] matEq (blk (blockBases G m N) i j m) (blk (identityMat (N*m)) i j m) m m := by
  intro G
  ipra_cases eq_or_ne i j as [e,ne] with [h,hi,hj]
  · ipra_rw [← e] using [subst_matEq,subst_blk]
    refine matEq_trans (diagonal G m hi) (matEq_trans ?_ (matEq_symm (blk_identityMat_diag _ _ _ _ hi (.eqRefl _))))
    have read : (i ≐ j) :: Γ ⊢[PRAAx] entry G i ≐ F := sequence_decode (var 1) hi
    ipra_rw [read] using [subst_matEq]
    exact h
  · exact matEq_trans (off_diagonal G m hi hj ne) (matEq_symm (blk_identityMat_off _ _ _ _ hi hj ne))

theorem repeated_identity (N : PTm n) (h : Γ ⊢[PRAAx] matEq F (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (blockBases (sequence (var 1) N F) m N) (identityMat (N*m)) (N*m) (N*m) := by
  apply matEq_of_blk
  ipra_enter [hi,hj] with [h] using [subst_matEq,subst_blk,subst_identityMat,subst_blockBases,subst_sequence]
  exact repeat_id h hi hj

#print axioms singleton_identity
#print axioms repeated_identity

end LeanProofs.IPRA.Analysis.RationalBlockProjection
