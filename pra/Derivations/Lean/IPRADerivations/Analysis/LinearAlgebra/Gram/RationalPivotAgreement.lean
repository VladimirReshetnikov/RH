import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices
import IPRADerivations.Foundations.BoundedInduction

/-! # Schur pivots depend only on principal blocks

The matrices may have different dimensions and need not be symmetric.
A single induction covers a leading block, the full matrix and a restart
on a trailing block after the first pivots have been eliminated.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPivotAgreement

open_ipra
open RationalMatrixAlgebra
open RationalSymmetricFactorization
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalAlgebra (multiply_congr)
open RationalLocalLattice (subMat_zero_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision
  (rationalEq_trans subtract_congr divide_congr rationalEq_of_eq subtract_rationalEq_congr
   divide_rationalEq_congr multiply_rationalEq_congr subst_positive)
open RationalPrimeValuation (nonzero subst_nonzero nonzero_iff_of_rationalEq)
open RationalOrderLaws (positive_of_rationalEq)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B a b r k : PTm n}

/-- One step uses just the current entry, two entries in the pivot row and the pivot. -/
theorem step (h : Γ ⊢[PRAAx] matEq A B r r)
    (hz : Γ ⊢[PRAAx] nonzero (cell A k k)) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] matEq (schurStep A r k) (schurStep B r k) r r := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hk, h, hz] using
    [subst_matEq, subst_cell, subst_rationalEq, subst_nonzero, subst_schurStep]
  have prod := multiply_rationalEq_congr (matEq_at h hk hi) (matEq_at h hk hj)
  have quot := divide_rationalEq_congr hz (rationalEq_of_eq prod) (matEq_at h hk hk)
  have diff := subtract_rationalEq_congr (matEq_at h hi hj) (rationalEq_of_eq quot)
  exact rationalEq_of_eq ((schur_step_cell _ _ _ _ _ hi hj).eqTrans
    (diff.eqTrans (schur_step_cell _ _ _ _ _ hi hj).eqSymm))

/-- A Schur update commutes with extracting a principal block, at the level
of the actual generated codes. No denominator condition is needed here. -/
theorem step_slice (A : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] le (p + b) a)
    (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] subMat (schurStep A a (p + k)) p p b b ≐
      schurStep (subMat A p p b b) b k := by
  ipra_table_ext [hi, hj] with [hp, hk] using [subst_subMat, subst_schurStep]
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (schur_step_cell _ _ _ _ _ (le_trans (Order.add_lt_add_left _ hi) hp)
    (le_trans (Order.add_lt_add_left _ hj) hp)).eqTrans ?_
  refine Prf.eqTrans ?_ (schur_step_cell _ _ _ _ _ hi hj).eqSymm
  exact (subtract_congr (subMat_at _ _ _ _ _ _ _ hi hj)
    (divide_congr (multiply_congr (subMat_at _ _ _ _ _ _ _ hk hi) (subMat_at _ _ _ _ _ _ _ hk hj))
      (subMat_at _ _ _ _ _ _ _ hk hk))).eqSymm

/-- Restart elimination at offset `p` on a matrix representing the residual
block there. Nonzero pivots on either side suffice to continue the comparison. -/
theorem residual_slice {p : PTm n} (hp : Γ ⊢[PRAAx] le (p + b) a)
    (h : Γ ⊢[PRAAx] matEq (subMat (residual A a p) p p b b) B b b)
    (hz : Γ ⊢[PRAAx] nonzeroPivots A a ⋎ nonzeroPivots B b) (hk : Γ ⊢[PRAAx] le k b) :
    Γ ⊢[PRAAx] matEq (subMat (residual A a (p + k)) p p b b) (residual B b k) b b := by
  ipra_binduct_upto k using [subst_matEq, subst_subMat, subst_residual]
  · ipra_rw [add_zero p, residual_zero B b] using [subst_matEq, subst_subMat, subst_residual]
    exact h
  · ipra_step [ih, hi] with [hp, hk, hz] using [subst_matEq, subst_subMat, subst_residual, subst_nonzeroPivots]
    ipra_scope i _ Δ shifting [A, a, B, b, p]
    have hb := le_trans hi hk
    have hn : Δ ⊢[PRAAx] nonzero (pivot B' b' i) := by
      refine .orE hz ?_ (nonzero_pivot_at Prf.hyp0 hb.wk)
      have he := rationalEq_trans (rationalEq_of_eq (subMat_at _ _ _ _ _ _ _ hb hb).eqSymm)
        (matEq_at ih hb hb)
      exact (nonzero_iff_of_rationalEq he.wk).iffMp
        (nonzero_pivot_at Prf.hyp0 (le_trans (Order.add_lt_add_left _ hb.wk) hp.wk))
    ipra_rw [add_succ p' i, residual_succ A' a' (p' + i), residual_succ B' b' i] using
      [subst_matEq, subst_subMat, subst_residual, subst_schurStep]
    exact matEq_trans (matEq_of_eq (step_slice _ hp hb))
      (matEq_symm (step (matEq_symm ih) hn hb))

/-- Reading a leading square simply restricts the range of indices. -/
theorem leading (A r : PTm n) :
    Γ ⊢[PRAAx] matEq A (subMat A zero zero r r) r r := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_subMat, subst_rationalEq, subst_cell]
  exact rationalEq_of_eq (subMat_zero_at _ _ _ _ _ hi hj).eqSymm

theorem residual_eq (ha : Γ ⊢[PRAAx] le b a) (h : Γ ⊢[PRAAx] matEq A B b b)
    (hz : Γ ⊢[PRAAx] nonzeroPivots A a ⋎ nonzeroPivots B b) (hk : Γ ⊢[PRAAx] le k b) :
    Γ ⊢[PRAAx] matEq (residual A a k) (residual B b k) b b := by
  have base : Γ ⊢[PRAAx] matEq (subMat (residual A a zero) zero zero b b) B b b := by
    ipra_rw [residual_zero A a] using [subst_subMat, subst_matEq]
    exact matEq_trans (matEq_symm (leading A b)) h
  have hs := residual_slice (le_congr (zero_add b).eqSymm (.eqRefl a) ha) base hz hk
  ipra_rw [zero_add k] at hs using [subst_matEq, subst_subMat, subst_residual]
  exact matEq_trans (leading _ _) hs

theorem pivot_eq (ha : Γ ⊢[PRAAx] le b a) (h : Γ ⊢[PRAAx] matEq A B b b)
    (hz : Γ ⊢[PRAAx] nonzeroPivots A a ⋎ nonzeroPivots B b) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] rationalEq (pivot A a k) (pivot B b k) :=
  matEq_at (residual_eq ha h hz (le_of_lt hk)) hk hk

theorem positive_of_agreement (ha : Γ ⊢[PRAAx] le b a)
    (h : Γ ⊢[PRAAx] matEq A B b b) (hp : Γ ⊢[PRAAx] positivePivots A a) :
    Γ ⊢[PRAAx] positivePivots B b := by
  unfold positivePivots
  ipra_enter [hk] with [ha, h, hp] using [subst_matEq, subst_positivePivots, subst_positive, subst_pivot]
  exact positive_of_rationalEq (positive_pivot_at hp (le_trans hk ha))
    (pivot_eq ha h (.orI₁ (positive_pivots_nonzero _ _ hp)) hk)

theorem positive_of_block (ha : Γ ⊢[PRAAx] le b a)
    (h : Γ ⊢[PRAAx] matEq (subMat A zero zero b b) B b b) (hp : Γ ⊢[PRAAx] positivePivots A a) :
    Γ ⊢[PRAAx] positivePivots B b :=
  positive_of_agreement ha (matEq_trans (leading A b) h) hp

#print axioms pivot_eq
#print axioms positive_of_block

end LeanProofs.IPRA.Analysis.RationalPivotAgreement
