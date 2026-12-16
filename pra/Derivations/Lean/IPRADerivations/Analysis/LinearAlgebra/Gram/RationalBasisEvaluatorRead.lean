import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorVector

/-! # A column as successive multiples of standard basis vectors

Only the first h rows of the padded column are read. Advancing its
cutoff from k to k+1 changes only row k. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (vcatMat subst_vcatMat vcatMat_top vcatMat_bot)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matAdd matAdd_at subst_matAdd)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode
  multiply_zero_right multiply_one_right add_zero_left add_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {i h k : PTm n}

def initial (z h k : PTm n) := vcatMat z (zeroMat h one) k h one

ipra_subst initial [subst_vcatMat,subst_zeroMat]

private theorem initial_zero_at (z : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] cell (initial z h k) i zero ≐ scalarZero :=
  (vcatMat_bot _ _ k h one i zero hk (lt_of_lt_of_le hi (le_add_left h k)) (le_refl one)).eqTrans
    (zeroMat_at _ _ _ _ (lt_of_le_of_lt (Common.monus_le_self i k) hi) (le_refl one))

theorem initial_zero (z h : PTm n) :
    Γ ⊢[PRAAx] matEq (initial z h zero) (zeroMat h one) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_initial,subst_zeroMat]
  ipra_rw [lt_one_eq_zero hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((initial_zero_at _ hi (zero_le _)).eqTrans
    (zeroMat_at _ _ _ _ hi (le_refl one)).eqSymm)

theorem initial_full (z h : PTm n) : Γ ⊢[PRAAx] matEq (initial z h h) z h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_initial]
  exact rationalEq_of_eq (vcatMat_top _ _ _ _ _ _ _ hi hj)

private theorem initial_off (z : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (off : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] cell (initial z h (succ k)) i zero ≐ cell (initial z h k) i zero := by
  ipra_rcases lt_or_le i (succ k) as low | high with [hi,off]
  · exact (vcatMat_top _ _ _ _ _ _ _ low (le_refl one)).eqTrans
      (vcatMat_top _ _ _ _ _ _ _ (Order.lt_of_le_of_ne (Order.le_of_lt_succ low) off) (le_refl one)).eqSymm
  exact (initial_zero_at _ hi high).eqTrans (initial_zero_at _ hi (le_of_lt high)).eqSymm

private theorem initial_cell (z : PTm n) (hk : Γ ⊢[PRAAx] lt k h) (hi : Γ ⊢[PRAAx] lt i h) :
    let V := scaleMat (cell z k zero) (stdCol h k) h one
    Γ ⊢[PRAAx] rationalEq (cell (matAdd (initial z h k) V h one) i zero)
      (cell (initial z h (succ k)) i zero) := by
  intro V
  have sum := matAdd_at (initial z h k) V h one i zero hi (le_refl one)
  have scaled := scaleMat_at (cell z k zero) (stdCol h k) h one i zero hi (le_refl one)
  ipra_rcases eq_or_ne i k as hit | off with [hk,hi,sum,scaled]
  · have low := lt_congr hit.eqSymm (.eqRefl _) (le_refl (succ k))
    have eq := (vcatMat_top z (zeroMat h one) (succ k) h one i zero low (le_refl one)).eqTrans
      (cell_congr (.eqRefl z) hit (.eqRefl _))
    have val := (scaled.eqTrans (multiply_congr (.eqRefl _) (stdCol_diag _ _ _ hi hk hit))).eqTrans
      (multiply_one_right _)
    have start := initial_zero_at z hi (le_congr (.eqRefl _) hit.eqSymm (le_refl _))
    exact rationalEq_trans (rationalEq_of_eq ((sum.eqTrans (add_congr start val)).eqTrans (add_zero_left _)))
      (rationalEq_trans (rationalEq_recode _) (rationalEq_trans (rationalEq_recode _)
        (rationalEq_of_eq eq.eqSymm)))
  have val := (scaled.eqTrans (multiply_congr (.eqRefl _) (stdCol_off _ _ _ hi hk off))).eqTrans
    (multiply_zero_right _)
  exact rationalEq_trans (rationalEq_of_eq ((sum.eqTrans (add_congr (.eqRefl _) val)).eqTrans
    (add_zero_right _))) (rationalEq_trans (rationalEq_recode _) (rationalEq_of_eq (initial_off z hi off).eqSymm))

theorem initial_succ (z : PTm n) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (initial z h (succ k))
      (matAdd (initial z h k) (scaleMat (cell z k zero) (stdCol h k) h one) h one) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hk] using [subst_initial,subst_cell,subst_rationalEq,subst_matAdd,
    subst_scaleMat,subst_stdCol]
  ipra_rw [lt_one_eq_zero hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_symm (initial_cell _ hk hi)

#print axioms initial_succ

end LeanProofs.IPRA.Analysis.RationalSplitColumn
