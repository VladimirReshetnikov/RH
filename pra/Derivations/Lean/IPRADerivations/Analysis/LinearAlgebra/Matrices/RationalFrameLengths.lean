import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumnBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice

/-! # Short columns in a rectangular Gram metric

For S of full column rank the squared lengths of S X control the
chosen columns in the Gram metric of S. The squared lengths of S
itself control the coordinate vectors used for basis completion. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalDivision (rationalEq_symm)
open RationalFullRankSolver (fullColumns subst_fullColumns gram_of_rank)
open RationalIndependentColumns (columnCap subst_columnCap column_cap_at column_cap_gram
  selectedRank selectedBlock independent_short_columns)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric)
open RationalOrthogonalBasis (metricGram_diag_eq_quadForm rationalLE_of_rationalEq_left)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J S X b k d u a c : PTm n}

def diagonalCap (G m c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    rationalLE (cell (Syn.shift G) (var 0) (var 0)) (Syn.shift c))

ipra_subst diagonalCap [Syn.subst_shift,Syn.shift_subst,subst_rationalLE,subst_cell]

theorem diagonal_of_columns (cap : Γ ⊢[PRAAx] columnCap J S b d c) :
    Γ ⊢[PRAAx] diagonalCap (metricGram J S b d) d c := by
  unfold diagonalCap
  ipra_enter [hi] with [cap] using
    [subst_columnCap,subst_rationalLE,subst_cell,subst_metricGram]
  exact rationalLE_of_rationalEq_left (rationalEq_symm (metricGram_diag_eq_quadForm _ _ _ _ _ hi))
    (column_cap_at cap hi)

theorem gram_code (S b : PTm n) (dim : Γ ⊢[PRAAx] k ≐ d) :
    Γ ⊢[PRAAx] gram S b k ≐ metricGram (identityMat b) S b d := by
  unfold gram
  ipra_rw [dim] using [subst_matMul,subst_transpose]
  exact product_code (matEq_symm (matMul_congr_left S d b d (matMul_id_right (transpose S b d) d b)))

theorem gram_caps (rank : Γ ⊢[PRAAx] fullColumns S b k) (dim : Γ ⊢[PRAAx] k ≐ d)
    (short : Γ ⊢[PRAAx] columnCap (identityMat b) (matMul S X b d u) b u a)
    (aux : Γ ⊢[PRAAx] columnCap (identityMat b) S b d c) :
    let G := gram S b k
    Γ ⊢[PRAAx] symmetric G d ⋏ positivePivots G d ⋏ columnCap G X d u a ⋏ diagonalCap G d c := by
  dsimp only
  ipra_rw [gram_code S b dim] using
    [subst_symmetric,subst_positivePivots,subst_columnCap,subst_diagonalCap]
  ipra_rw [dim] at rank using [subst_fullColumns]
  have sym := RationalIdentityMetric.sym (Γ := Γ) b
  exact .andI (metricGram_symmetric _ _ _ _ sym)
    (.andI (gram_of_rank _ _ _ _ sym (RationalIdentityMetric.pivots b) rank)
      (.andI (column_cap_gram short) (diagonal_of_columns aux)))

def completionCaps (G X d u a c : PTm n) :=
  symmetric G d ⋏ positivePivots G d ⋏ positivePivots (metricGram G X d u) u ⋏
    columnCap G X d u a ⋏ diagonalCap G d c

theorem completion_of_lengths (rank : Γ ⊢[PRAAx] fullColumns S b k)
    (dim : Γ ⊢[PRAAx] k ≐ d) (hx : Γ ⊢[PRAAx] fullColumns X d u)
    (short : Γ ⊢[PRAAx] columnCap (identityMat b) (matMul S X b d u) b u a)
    (aux : Γ ⊢[PRAAx] columnCap (identityMat b) S b d c) :
    Γ ⊢[PRAAx] completionCaps (gram S b k) X d u a c := by
  have h := gram_caps rank dim short aux
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (.andI (gram_of_rank _ _ _ _ h.andE₁ h.andE₂.andE₁ hx) h.andE₂.andE₂))

theorem completion_from_pool {t : PTm n} (rank : Γ ⊢[PRAAx] fullColumns S b k)
    (dim : Γ ⊢[PRAAx] k ≐ d)
    (enough : Γ ⊢[PRAAx] le u (selectedRank (gram S b k) X d t))
    (short : Γ ⊢[PRAAx] columnCap (identityMat b) (matMul S X b d t) b t a)
    (aux : Γ ⊢[PRAAx] columnCap (identityMat b) S b d c) :
    let G := gram S b k
    Γ ⊢[PRAAx] completionCaps G (selectedBlock G X d t u) d u a c := by
  have h := gram_caps rank dim short aux
  have pick := independent_short_columns _ _ _ _ _ _ h.andE₁ h.andE₂.andE₁ enough h.andE₂.andE₂.andE₁
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI pick.andE₁
    (.andI pick.andE₂ h.andE₂.andE₂.andE₂)))

#print axioms diagonal_of_columns
#print axioms gram_code
#print axioms gram_caps
#print axioms completion_of_lengths
#print axioms completion_from_pool

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
