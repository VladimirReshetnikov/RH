import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.BoundedInductTactic

/-! # The identity as a positive definite rational metric -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIdentityMetric

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalOrthogonalBasis (positive_of_rationalEq)
open private positive_natCode_one from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open RationalBlockTriangular (transpose_identityMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose)
open RationalSymmetricFactorization

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sym (m : PTm n) : Γ ⊢[PRAAx] symmetric (identityMat m) m :=
  symmetric_of_matEq_transpose (transpose_identityMat m)

variable {A m i j k : PTm n}

def zeroAbove (A j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶ rationalEq (cell (Syn.shift A) (var 0) (Syn.shift j)) scalarZero)

private def unchanged (A m j k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ rationalEq
    (cell (residual (Syn.shift A) (Syn.shift m) (Syn.shift k)) (var 0) (Syn.shift j))
    (cell (Syn.shift A) (var 0) (Syn.shift j)))

ipra_subst zeroAbove [subst_cell,subst_scalarZero,subst_rationalEq,Syn.shift_subst,Syn.subst_shift]
ipra_subst unchanged [subst_cell,subst_residual,subst_rationalEq,Syn.shift_subst,Syn.subst_shift]

private theorem unchanged_at (ih : Γ ⊢[PRAAx] unchanged A m j k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell (residual A m k) i j) (cell A i j) := by
  ipra_elim ih at i with [hi] using [unchanged,subst_cell,subst_residual,subst_rationalEq]

private theorem next_cell (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k j)
    (z : Γ ⊢[PRAAx] zeroAbove A j) (ih : Γ ⊢[PRAAx] unchanged A m j k)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell (residual A m (succ k)) i j) (cell A i j) := by
  let R := residual A m k
  have h : Γ ⊢[PRAAx] rationalEq (cell A k j) scalarZero := by
    ipra_elim z at k with [hk] using [zeroAbove,subst_cell,subst_scalarZero,subst_rationalEq]
  have zero := rationalEq_trans (unchanged_at ih (lt_of_lt_of_le hk (le_of_lt hj))) h
  have prod := (multiply_rationalEq_congr (rationalEq_refl (cell R k i)) zero).eqTrans
    (multiply_zero_right _)
  have quot := (divide_congr prod (.eqRefl (cell R k k))).eqTrans (divide_zero_left _)
  have step := (cell_congr (residual_succ A m k) (.eqRefl i) (.eqRefl j)).eqTrans
    (schur_step_cell R m k i j hi hj)
  exact rationalEq_trans (rationalEq_of_eq (step.eqTrans
    ((subtract_rationalEq_congr (unchanged_at ih hi) (rationalEq_of_eq quot)).eqTrans
      (subtract_zero_right _)))) (rationalEq_recode _)

private theorem advance (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k j)
    (z : Γ ⊢[PRAAx] zeroAbove A j) (ih : Γ ⊢[PRAAx] unchanged A m j k) :
    Γ ⊢[PRAAx] unchanged A m j (succ k) := by
  unfold unchanged
  ipra_enter [hi] with [ih,hk,hj,z] using [subst_cell,subst_residual,subst_rationalEq,
    subst_zeroAbove,subst_unchanged]
  exact next_cell hj hk z ih hi

/-- Elimination does not change the pivot of a column whose earlier entries are zero. -/
theorem pivot_of_zero_above (hj : Γ ⊢[PRAAx] lt j m) (z : Γ ⊢[PRAAx] zeroAbove A j) :
    Γ ⊢[PRAAx] rationalEq (pivot A m j) (cell A j j) := by
  suffices h : Γ ⊢[PRAAx] unchanged A m j j from unchanged_at h hj
  suffices all : ∀ k : PTm n, (Γ ⊢[PRAAx] le k j) → (Γ ⊢[PRAAx] unchanged A m j k) from
    all j (le_refl j)
  intro k hk
  ipra_binduct_upto k using [subst_unchanged]
  · unfold unchanged
    ipra_enter [_hi] using [subst_cell,subst_residual,subst_rationalEq]
    exact rationalEq_of_eq (cell_congr (residual_zero _ _) (.eqRefl _) (.eqRefl _))
  · ipra_step [ih,hlt] with [hk,hj,z] using [subst_zeroAbove]
    exact advance hj (lt_of_lt_of_le hlt hk) z ih

theorem pivot_positive (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] positive (pivot (identityMat m) m j) := by
  have z : Γ ⊢[PRAAx] zeroAbove (identityMat m) j := by
    unfold zeroAbove
    ipra_enter [hi] with [hj] using [subst_cell,subst_identityMat,subst_rationalEq,subst_scalarZero]
    exact rationalEq_of_eq (identityMat_off _ _ _ (lt_of_lt_of_le hi (le_of_lt hj)) hj (Common.ne_of_lt hi))
  have diag := rationalEq_of_eq (identityMat_diag m j j hj hj (.eqRefl _))
  exact positive_of_rationalEq positive_natCode_one
    (rationalEq_symm (rationalEq_trans (pivot_of_zero_above hj z) diag))

theorem pivots (m : PTm n) : Γ ⊢[PRAAx] positivePivots (identityMat m) m := by
  unfold positivePivots
  ipra_enter [hj] using [subst_identityMat,subst_positive,subst_pivot]
  exact pivot_positive hj

#print axioms sym
#print axioms pivots

end LeanProofs.IPRA.Analysis.RationalIdentityMetric
