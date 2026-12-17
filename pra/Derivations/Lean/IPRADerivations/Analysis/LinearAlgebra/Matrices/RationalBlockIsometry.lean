import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionChange
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-!
# Isometries permuting a list of rational quadratic forms

A block column lands in its designated target summand. Distinct targets
give zero cross terms, and on each diagonal block the Gram matrix is the
pullback of that target form. No positivity or rank hypotheses are needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (distinct_entries)
open GaussianRationalRowIndependence (transpose)
open RationalBlockRank (rowSelector selector subst_selector row_block)
open RationalBlockSchur (blk subst_blk matEq_of_blk)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalFullRankSolver (blockBases subst_blockBases)
open RationalLocalOptimalCarry (transpose_transpose transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalProjectionChange (project_between)
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T F tags V m N i j k l A B G Y : PTm n}

/-- In block column j, every block outside row i vanishes. -/
def offColumn (T m N i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
    matEq (blk (Syn.shift T) (var 0) (Syn.shift j) (Syn.shift m))
      (zeroMat (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst offColumn [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_blk,subst_zeroMat]

theorem offColumn_at (off : Γ ⊢[PRAAx] offColumn T m N i j)
    (hk : Γ ⊢[PRAAx] lt k N) (ne : Γ ⊢[PRAAx] neg (k ≐ i)) :
    Γ ⊢[PRAAx] matEq (blk T k j m) (zeroMat m m) m m := by
  ipra_elim off at k with [hk,ne] using [offColumn,subst_matEq,subst_blk,subst_zeroMat]

private theorem sparse_at (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (main : Γ ⊢[PRAAx] matEq (blk T i j m) A m m)
    (off : Γ ⊢[PRAAx] offColumn T m N i j) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] matEq (blk (matMul T (selector N m j) (N*m) (N*m) m) k zero m)
      (blk (matMul (selector N m i) A (N*m) m m) k zero m) m m := by
  refine matEq_trans (matEq_symm (row_block _ m hk)) (matEq_trans
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matEq_trans (project_block _ m hk hj) ?_))
  refine matEq_symm (matEq_trans (matEq_symm (row_block _ m hk))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_))
  ipra_cases eq_or_ne k i as [eq,ne] with [main,off,hi,hk]
  · ipra_rw [eq] using [subst_matEq,subst_matMul,RationalBlockRank.subst_rowSelector,subst_blk]
    exact matEq_trans (matMul_congr_left _ _ _ _ (selector_diag m hi))
      (matEq_trans (matMul_id_left _ _ _) (matEq_symm main))
  exact matEq_trans (matMul_congr_left _ _ _ _ (selector_off m hk hi ne))
    (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (offColumn_at off hk ne)))

theorem column_of_sparse (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (main : Γ ⊢[PRAAx] matEq (blk T i j m) A m m) (off : Γ ⊢[PRAAx] offColumn T m N i j) :
    Γ ⊢[PRAAx] matEq (matMul T (selector N m j) (N*m) (N*m) m)
      (matMul (selector N m i) A (N*m) m m) (N*m) m := by
  refine matEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul m) ?_
  apply matEq_of_blk
  ipra_enter [hk,hz] with [hi,hj,main,off] using
    [subst_matEq,subst_matMul,subst_selector,subst_blk,subst_offColumn]
  ipra_rw [lt_one_eq_zero hz] using [subst_matEq,subst_blk]
  exact sparse_at hi hj main off hk

theorem transpose_selector (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (transpose (selector N m i) (N*m) m) (rowSelector N m i) m (N*m) :=
  matEq_trans (transpose_congr_matEq (matEq_symm (transpose_row m hi)))
    (transpose_transpose _ _ _)

theorem transpose_column (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N)
    (a : Γ ⊢[PRAAx] matEq (matMul T (selector N m i) (N*m) (N*m) m)
      (matMul (selector N m k) A (N*m) m m) (N*m) m) :
    Γ ⊢[PRAAx] matEq (matMul (rowSelector N m i) (transpose T (N*m) (N*m)) m (N*m) (N*m))
      (matMul (transpose A m m) (rowSelector N m k) m m (N*m)) m (N*m) := by
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm (transpose_selector m hi))) ?_
  refine matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _))
    (matEq_trans (transpose_congr_matEq a) ?_)
  exact matEq_trans (transpose_matMul _ _ _ _ _) (matMul_congr_right _ _ _ _ (transpose_selector m hk))

/-- Read a block of a pullback using only the two selected block columns. -/
theorem project_metric (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (hk : Γ ⊢[PRAAx] lt k N) (hl : Γ ⊢[PRAAx] lt l N)
    (a : Γ ⊢[PRAAx] matEq (matMul T (selector N m i) (N*m) (N*m) m)
      (matMul (selector N m k) A (N*m) m m) (N*m) m)
    (b : Γ ⊢[PRAAx] matEq (matMul T (selector N m j) (N*m) (N*m) m)
      (matMul (selector N m l) B (N*m) m m) (N*m) m)
    (g : Γ ⊢[PRAAx] matEq (blk G k l m) Y m m) :
    Γ ⊢[PRAAx] matEq (blk (metricGram G T (N*m) (N*m)) i j m)
      (matMul (matMul (transpose A m m) Y m m m) B m m m) m m :=
  matEq_trans (matEq_symm (project_block _ m hi hj))
    (project_between (transpose_column hi hk a) b (matEq_trans (project_block G m hk hl) g))

def blockIsometries (F T tags V m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let j := var 0
    let i := entry (Syn.shift tags) j
    let A := entry (Syn.shift V) j
    let h := Syn.shift m
    let r := Syn.shift N
    lt i r ⋏
      matEq (matMul (Syn.shift T) (selector r h j) (r*h) (r*h) h)
        (matMul (selector r h i) A (r*h) h h) (r*h) h ⋏
      matEq (metricGram (entry (Syn.shift F) i) A h h) (entry (Syn.shift F) j) h h)

ipra_subst blockIsometries [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_matEq,subst_matMul,
  subst_metricGram,subst_selector]

theorem blockIsometries_at (h : Γ ⊢[PRAAx] blockIsometries F T tags V m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (entry tags j) N ⋏
      matEq (matMul T (selector N m j) (N*m) (N*m) m)
        (matMul (selector N m (entry tags j)) (entry V j) (N*m) m m) (N*m) m ⋏
      matEq (metricGram (entry F (entry tags j)) (entry V j) m m) (entry F j) m m := by
  ipra_elim h at j with [hj] using
    [blockIsometries,subst_entry,subst_matEq,subst_matMul,subst_metricGram,subst_selector]

theorem isometry_at (hd : Γ ⊢[PRAAx] distinct tags N)
    (h : Γ ⊢[PRAAx] blockIsometries F T tags V m N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let H := blockBases F m N
    Γ ⊢[PRAAx] matEq (blk (metricGram H T (N*m) (N*m)) i j m) (blk H i j m) m m := by
  intro H
  have a := blockIsometries_at h hi
  ipra_cases eq_or_ne i j as [eq,ne] with [hd,h,a,hi,hj]
  · ipra_rw [← eq] using [subst_matEq,subst_blk]
    exact matEq_trans (project_metric hi hi a.andE₁ a.andE₁ a.andE₂.andE₁ a.andE₂.andE₁
      (diagonal F m a.andE₁)) (matEq_trans a.andE₂.andE₂ (matEq_symm (diagonal F m hi)))
  have b := blockIsometries_at h hj
  have diff := distinct_entries _ _ _ _ hd hi hj ne
  refine matEq_trans (project_metric hi hj a.andE₁ b.andE₁ a.andE₂.andE₁ b.andE₂.andE₁
    (off_diagonal F m a.andE₁ b.andE₁ diff)) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_zero_right _ _ _ _))
    (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (off_diagonal F m hi hj ne)))

theorem block_isometry (hd : Γ ⊢[PRAAx] distinct tags N)
    (h : Γ ⊢[PRAAx] blockIsometries F T tags V m N) :
    Γ ⊢[PRAAx] matEq (metricGram (blockBases F m N) T (N*m) (N*m)) (blockBases F m N) (N*m) (N*m) := by
  apply matEq_of_blk
  ipra_enter [hi,hj] with [hd,h] using [subst_distinct,subst_blockIsometries,subst_matEq,
    subst_blk,subst_metricGram,subst_blockBases]
  exact isometry_at hd h hi hj

#print axioms column_of_sparse
#print axioms project_metric
#print axioms block_isometry

end LeanProofs.IPRA.Analysis.RationalBlockProjection
