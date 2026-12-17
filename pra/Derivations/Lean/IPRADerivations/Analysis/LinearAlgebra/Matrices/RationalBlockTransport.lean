import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointBlocks
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantTransport

/-! # Test a change of block coordinates on the original blocks

Project on the left and include on the right. The inverse of a block
sum intertwines each inclusion with the inverse on that block. Thus
each output block depends on just one input block and two local bases. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockSchur (blk subst_blk allBlocksIntegral integralRect_of_blocks)
open RationalDeterminantFamily (regular subst_regular regular_at transport subst_transport)
open RationalFullRankSolver (blockBases subst_blockBases full_block_bases leftInverse)
open RationalIntegralBlocks (wf_blk)
open RationalMatrixAlgebra
open RationalProjectionChange (inverse_intertwine project_change)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F G X m N i j : PTm n}

theorem transport_block (F X : PTm n) (hg : Γ ⊢[PRAAx] regular G m N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let Y := transport (blockBases F m N) X (blockBases G m N) (N*m)
    Γ ⊢[PRAAx] matEq (blk Y i j m) (transport (entry F i) (blk X i j m) (entry G j) m) m m := by
  intro Y
  have e := inverse_intertwine (full_block_bases hg) (regular_at hg hj) (project_cols G m hj)
  exact matEq_trans (matEq_symm (project_block Y m hi hj))
    (project_change (project_rows F m hi) e (project_block X m hi hj))

def blockTests (p F X G m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      let k := Syn.shift (Syn.shift m)
      integralRect (Syn.shift (Syn.shift p))
        (transport (entry (Syn.shift (Syn.shift F)) (var 1))
          (blk (Syn.shift (Syn.shift X)) (var 1) (var 0) k)
          (entry (Syn.shift (Syn.shift G)) (var 0)) k) k k))

ipra_subst blockTests [Syn.subst_shift,Syn.shift_subst,subst_integralRect,subst_transport,subst_entry,subst_blk]

theorem blockTests_at (h : Γ ⊢[PRAAx] blockTests p F X G m N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integralRect p (transport (entry F i) (blk X i j m) (entry G j) m) m m := by
  ipra_specialize h at i as row with [hi] using
    [blockTests,Syn.subst_shift,Syn.shift_subst,subst_integralRect,subst_transport,subst_entry,subst_blk]
  ipra_elim row at j with [hj] using [Syn.subst_subst,Syn.inst_succ,Syn.subst_id,
    subst_integralRect,subst_transport,subst_entry,subst_blk]

theorem integral_transport (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] regular G m N)
    (h : Γ ⊢[PRAAx] blockTests p F X G m N) :
    Γ ⊢[PRAAx] integralRect p
      (transport (blockBases F m N) X (blockBases G m N) (N*m)) (N*m) (N*m) := by
  apply integralRect_of_blocks
  unfold allBlocksIntegral
  ipra_enter [hi,hj] with [hp,hg,h] using [subst_blockTests,subst_prime,subst_regular,subst_integralRect,
    subst_transport,subst_blockBases,subst_blk]
  ipra_scope [i,j] sh Δ shifting [F,X]
  have e := transport_block F' X' hg hi hj
  refine integralRect_congr_matEq _ _ _ _ _ hp (wf_blk (wellFormedRect_matMul _ _ _ _ _) hi hj) e ?_
  exact blockTests_at h hi hj

#print axioms transport_block
#print axioms integral_transport

end LeanProofs.IPRA.Analysis.RationalBlockProjection
