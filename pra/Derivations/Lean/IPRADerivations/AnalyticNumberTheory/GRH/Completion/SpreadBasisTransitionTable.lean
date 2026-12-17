import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTransitionBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTransport

/-! # Assemble the local action on the classes of one cell

The table K supplies colour matrices and determinant factors for
each class transition. Blocks outside the support require no data.
The local row bases are computed from the class gauges alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockProjection (blockTests integral_transport)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantFamily (regular transport subst_transport)
open RationalFullRankSolver (subst_fullColumns)
open RationalLocalLattice (row_basis_full)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stepAt (p S q c C T m N V K i j : PTm n) :=
  let k := count (cellDiagram S q c) (columns S)
  blockStep p S q c (entry C i) (entry T i) (entry C j) (entry T j) m N
    (blk V i j k) (cell K i j)

def transitionTable (p S q c C T m N r V K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
      stepAt (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift q))
        (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift C)) (Syn.shift (Syn.shift T))
        (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift V))
        (Syn.shift (Syn.shift K)) (var 1) (var 0)))

ipra_subst stepAt [subst_blockStep,subst_entry,subst_blk,subst_cell,subst_count,subst_cellDiagram,subst_columns]
ipra_subst transitionTable [Syn.subst_shift,Syn.shift_subst,subst_stepAt]

variable {p S q c C T m N r V K i j : PTm n}

theorem transition_at (h : Γ ⊢[PRAAx] transitionTable p S q c C T m N r V K)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] stepAt p S q c C T m N V K i j := by
  ipra_specialize h at i as row with [hi] using [transitionTable,Syn.subst_shift,Syn.shift_subst,subst_stepAt]
  ipra_elim row at j with [hj] using [Syn.subst_subst,Syn.inst_succ,Syn.subst_id,subst_stepAt]

variable (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (inputs : Γ ⊢[PRAAx] testRanks S q c C T m N r)

include hp hc ht inputs

theorem regular_tests :
    let D := cellDiagram S q c
    let d := columns S
    Γ ⊢[PRAAx] regular (testList p D d C T m N r) (count D d) r := by
  dsimp only
  unfold regular
  ipra_enter [hi] with [hp,hc,ht,inputs] using [subst_prime,subst_tableSize,subst_familyAt,
    subst_length,subst_testRanks,subst_testList,subst_entry,subst_fullColumns,subst_count,
    subst_cellDiagram,subst_columns]
  ipra_scope i sh Δ shifting [p,S,q,c,C,T,m,N]
  ipra_rw [testList_at p' (cellDiagram S' q' c') (columns S') C' T' m' N' hi] using [subst_fullColumns]
  have a := test_ranks_at inputs hi
  exact row_basis_full hp (twisted_test_full _ _ _ _ _ _ _ hc ht a.andE₁ a.andE₂)

theorem transition_tests (h : Γ ⊢[PRAAx] transitionTable p S q c C T m N r V K) :
    let D := cellDiagram S q c
    let d := columns S
    let L := testList p D d C T m N r
    Γ ⊢[PRAAx] blockTests p L V L (count D d) r := by
  dsimp only
  unfold blockTests
  ipra_enter [hi,hj] with [hp,hc,ht,inputs,h] using [subst_prime,subst_tableSize,subst_familyAt,
    subst_length,subst_testRanks,subst_transitionTable,subst_testList,subst_entry,subst_transport,
    subst_integralRect,subst_blk,subst_count,subst_cellDiagram,subst_columns]
  ipra_scope [i,j] sh Δ shifting [p,S,q,c,C,T,m,N,V,K]
  let D := cellDiagram S' q' c'
  let d := columns S'
  ipra_rw [testList_at p' D d C' T' m' N' hi,testList_at p' D d C' T' m' N' hj]
    using [subst_integralRect,subst_transport]
  exact block_step_integral (V := blk V' i j (count D d)) (data := cell K' i j)
    hp hc ht (test_ranks_at inputs hi) (test_ranks_at inputs hj) (transition_at h hi hj)

theorem transition_integral (h : Γ ⊢[PRAAx] transitionTable p S q c C T m N r V K) :
    let s := sumWidth S q c r
    let L := sumTest p S q c C T m N r
    Γ ⊢[PRAAx] integralRect p (transport L V L s) s s :=
  integral_transport hp (regular_tests hp hc ht inputs) (transition_tests hp hc ht inputs h)

#print axioms regular_tests
#print axioms transition_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
