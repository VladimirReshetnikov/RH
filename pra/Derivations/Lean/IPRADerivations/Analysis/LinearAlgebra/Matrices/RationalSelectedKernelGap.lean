import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelComplement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGap
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # A dimension-free gap for the selected kernel projector

The projector kills every selected column of the identity.
If its column j has any nonzero entry, the selector therefore
misses j, so row j of the selector is zero. The projector then
has diagonal entry 1 at j. Thus bounding just its diagonal
strictly below 1 in absolute value certifies full column rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra

open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalDivision (multiply_eq_zero_left rationalEq_of_eq rationalEq_symm rationalEq_trans
  rationalEq_recode subtract_congr subtract_zero_right)
open RationalElementaryMatrices (matMul_copy_col)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalGaussianEmbedding (embed subst_embed embed_equal scalarOne scalarZero subst_scalarZero
  bounded_fraction_iff)
open RationalIndependentColumns (selectionMap selection_at subst_selectionMap selectedRank
  columnSelector reader select_prefix selected_factorization)
open RationalKernelComplement (complement kill_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_at matSub_congr_matEq matEq_of_matSub_zero)
open RationalNonzero (not_nonzero_of_rationalEq_zero rationalEq_zero_of_not_nonzero)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalSelectedColumns (selected_at)
open RationalSignedInteger (natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J K Z C b k i j idx r l B T : PTm n}

private theorem selector_misses
    (kill : Γ ⊢[PRAAx] matEq (matMul K (selectionMap idx k r) k k r) (zeroMat k r) k r)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hl : Γ ⊢[PRAAx] lt l r) (valid : Γ ⊢[PRAAx] lt (cell idx zero l) k)
    (nz : Γ ⊢[PRAAx] nonzero (cell K i j)) :
    Γ ⊢[PRAAx] cell (selectionMap idx k r) j l ≐ scalarZero := by
  have hit := (selection_at idx k r _ l valid hl).eqTrans
    (identityMat_diag k _ _ valid valid (.eqRefl _))
  have z : Γ ⊢[PRAAx] rationalEq (cell K i (cell idx zero l)) scalarZero := by
    refine rationalEq_trans (rationalEq_symm (matMul_copy_col (A := K) hi hl valid hit ?_))
      (rationalEq_of_eq (RationalKernelColumn.entry_zero kill hi hl))
    ipra_enter [hu,ne] with [valid,hl] using [subst_selectionMap,subst_cell,subst_scalarZero]
    exact (selection_at _ _ _ _ _ hu hl).eqTrans (identityMat_off _ _ _ hu valid ne)
  refine (selection_at idx k r j l hj hl).eqTrans (identityMat_off _ _ _ hj valid ?_)
  ipra_enter [e] with [nz,z]
  ipra_rw [e] at nz using [subst_nonzero,subst_cell]
  exact not_nonzero_of_rationalEq_zero z nz

private theorem diagonal_of_missed_column
    (pick : Γ ⊢[PRAAx] absorbIdxMatch Z J b zero idx r k)
    (eq : Γ ⊢[PRAAx] matEq K (complement (selectionMap idx k r) C k r) k k)
    (kill : Γ ⊢[PRAAx] matEq (matMul K (selectionMap idx k r) k k r) (zeroMat k r) k r)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (nz : Γ ⊢[PRAAx] nonzero (cell K i j)) :
    Γ ⊢[PRAAx] rationalEq (cell K j j) scalarOne := by
  have z : Γ ⊢[PRAAx] cell (matMul (selectionMap idx k r) C k r k) j j ≐ scalarZero := by
    refine matMul_cell_zero hj hj ?_
    ipra_enter [hl] with [pick,kill,hi,hj,nz] using [subst_absorbIdxMatch,subst_matEq,
      subst_matMul,subst_selectionMap,subst_zeroMat,subst_nonzero,subst_cell,
      subst_multiply,subst_scalarZero]
    exact multiply_eq_zero_left (rationalEq_of_eq
      (selector_misses kill hi hj hl (selected_at pick hl).andE₁ nz))
  have e := (matSub_at (identityMat k) _ k k j j hj hj).eqTrans
    ((subtract_congr (identityMat_diag k j j hj hj (.eqRefl _)) z).eqTrans
      (subtract_zero_right scalarOne))
  exact rationalEq_trans (matEq_at eq hj hj)
    (rationalEq_trans (rationalEq_of_eq e) (rationalEq_recode scalarOne))

theorem diagonal_of_nonzero (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (nz : Γ ⊢[PRAAx] nonzero (cell (kernel J b k) i j)) :
    Γ ⊢[PRAAx] rationalEq (cell (kernel J b k) j j) scalarOne := by
  let G := identityMat b
  let d := selectedRank G J b k
  let S := columnSelector G J b k d
  let R := reader G J b k d
  have sg := RationalIdentityMetric.sym (Γ := Γ) b
  have pg := RationalIdentityMetric.pivots (Γ := Γ) b
  have fac := selected_factorization G J b k sg pg
  have pick := (select_prefix G J b k d sg pg (le_refl _)).andE₂
  have left := matEq_trans (matMul_assoc R J S d b k d)
    (matEq_trans (matMul_congr_right R d b d fac.andE₁) fac.andE₂.andE₂)
  have eq : Γ ⊢[PRAAx] matEq (kernel J b k) (complement S (matMul R J d b k) k d) k k :=
    matSub_congr_matEq (matEq_refl _ _ _) (matMul_assoc S R J k d b k)
  have kill := matEq_trans (matMul_congr_left S k k d eq) (kill_right left)
  exact diagonal_of_missed_column pick eq kill hi hj nz

def smallDiagonal (K k B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    bounded (embed (cell (Syn.shift K) (var 0) (var 0))) (Syn.shift B) (Syn.shift T))

ipra_subst smallDiagonal [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_embed,subst_cell]

theorem smallDiagonal_at (h : Γ ⊢[PRAAx] smallDiagonal K k B T) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (embed (cell K j j)) B T := by
  ipra_elim h at j with [hj] using [smallDiagonal,subst_bounded,subst_embed,subst_cell]

theorem smallDiagonal_of_entries (h : Γ ⊢[PRAAx] smallEntries K k k B T) :
    Γ ⊢[PRAAx] smallDiagonal K k B T := by
  unfold smallDiagonal
  ipra_enter [hj] with [h] using [subst_smallEntries,subst_bounded,subst_embed,subst_cell]
  exact smallEntries_at h hj hj

private theorem exclude_unit (hlt : Γ ⊢[PRAAx] lt B T)
    (h : Γ ⊢[PRAAx] bounded (embed scalarOne) B T) : Γ ⊢[PRAAx] Fm.bot := by
  have pos := le_trans (Common.one_le_succ B) hlt
  have v := (bounded_fraction_iff B (le_refl one) pos (natCode_represents one)).iffMp h
  have e := (congrMul (Γ := Γ) (zabs_ofNat one) (.eqRefl T)).eqTrans (one_mul T)
  exact le_lt_absurd _ (le_congr e (Common.mul_one_right B) v) hlt

theorem kernel_zero_of_small_diagonal (hlt : Γ ⊢[PRAAx] lt B T)
    (hs : Γ ⊢[PRAAx] smallDiagonal (kernel J b k) k B T) :
    Γ ⊢[PRAAx] matEq (kernel J b k) (zeroMat k k) k k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hlt,hs] using [subst_smallDiagonal,subst_kernel,subst_zeroMat,
    subst_cell,subst_rationalEq]
  refine rationalEq_trans ?_ (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)
  apply rationalEq_zero_of_not_nonzero
  ipra_enter [nz] with [hi,hj,hlt,hs]
  have e := embed_equal _ _ (diagonal_of_nonzero hi hj nz)
  exact exclude_unit hlt (bound_congr e (.eqRefl _) (.eqRefl _) (smallDiagonal_at hs hj))

theorem full_of_small_diagonal (hlt : Γ ⊢[PRAAx] lt B T)
    (hs : Γ ⊢[PRAAx] smallDiagonal (kernel J b k) k B T) :
    Γ ⊢[PRAAx] fullColumns J b k := by
  have z := kernel_zero_of_small_diagonal hlt hs
  unfold kernel at z
  exact full_of_left_inverse (matEq_symm (matEq_of_matSub_zero z))

#print axioms diagonal_of_nonzero
#print axioms smallDiagonal_at
#print axioms smallDiagonal_of_entries
#print axioms kernel_zero_of_small_diagonal
#print axioms full_of_small_diagonal

end LeanProofs.IPRA.Analysis.RationalInnerInverse
