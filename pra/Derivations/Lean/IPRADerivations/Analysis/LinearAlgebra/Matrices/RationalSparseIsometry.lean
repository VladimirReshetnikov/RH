import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIsometry

/-! # Isometry from the tagged blocks of a sparse matrix

Read the local action at the tagged row of each block column. If all
other blocks in that column vanish, these actions give the required
selector identities without a separate list of input matrices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct)
open RationalBlockRank (subst_selector)
open RationalBlockSchur (blk subst_blk)
open RationalFullRankSolver (blockBases)
open RationalMatrixAlgebra (matEq subst_matEq matEq_refl subst_matMul)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F T tags m N j : PTm n}

def sparseIsometries (F T tags m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let i := entry (Syn.shift tags) (var 0)
    let h := Syn.shift m
    lt i (Syn.shift N) ⋏ offColumn (Syn.shift T) h (Syn.shift N) i (var 0) ⋏
      matEq (metricGram (entry (Syn.shift F) i) (blk (Syn.shift T) i (var 0) h) h h)
        (entry (Syn.shift F) (var 0)) h h)

ipra_subst sparseIsometries [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_offColumn,
  subst_matEq,subst_metricGram,subst_blk]

theorem sparse_at (h : Γ ⊢[PRAAx] sparseIsometries F T tags m N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (entry tags j) N ⋏ offColumn T m N (entry tags j) j ⋏
      matEq (metricGram (entry F (entry tags j)) (blk T (entry tags j) j m) m m) (entry F j) m m := by
  ipra_elim h at j with [hj] using
    [sparseIsometries,subst_entry,subst_offColumn,subst_matEq,subst_metricGram,subst_blk]

private def taggedBody : PTm 2 :=
  blk (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) (var 0) (sndT (sndT (var 1)))

def taggedBlocks (T tags m N : PTm n) := sequence taggedBody N (pairT T (pairT tags m))

ipra_subst taggedBlocks [subst_sequence]

theorem tagged_at (T tags m : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (taggedBlocks T tags m N) j ≐ blk T (entry tags j) j m := by
  refine (sequence_decode taggedBody hj).eqTrans ?_
  ipra_eval [taggedBody,subst_blk,subst_entry]

theorem sparse_columns (h : Γ ⊢[PRAAx] sparseIsometries F T tags m N) :
    Γ ⊢[PRAAx] blockIsometries F T tags (taggedBlocks T tags m N) m N := by
  unfold blockIsometries
  ipra_enter [hj] with [h] using [subst_sparseIsometries,subst_taggedBlocks,subst_entry,
    subst_matEq,subst_matMul,subst_selector,subst_metricGram]
  ipra_scope j sh Δ shifting [T,tags,m]
  have a := sparse_at h hj
  refine .andI a.andE₁ (.andI ?_ ?_)
  · ipra_rw [tagged_at T' tags' m' hj] using [subst_matEq,subst_matMul]
    exact column_of_sparse a.andE₁ hj (matEq_refl _ _ _) a.andE₂.andE₁
  · ipra_rw [tagged_at T' tags' m' hj] using [subst_matEq,subst_metricGram]
    exact a.andE₂.andE₂

theorem sparse_isometry (hd : Γ ⊢[PRAAx] distinct tags N)
    (h : Γ ⊢[PRAAx] sparseIsometries F T tags m N) :
    Γ ⊢[PRAAx] matEq (metricGram (blockBases F m N) T (N*m) (N*m)) (blockBases F m N) (N*m) (N*m) :=
  block_isometry hd (sparse_columns h)

#print axioms sparse_isometry

end LeanProofs.IPRA.Analysis.RationalBlockProjection
