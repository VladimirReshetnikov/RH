import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedLists
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTestedBlocks

/-! # Short bases and square tests for a list of classes

The shape and degree constraints are common to all the classes.
Within each class the inputs are checked in the original dimensions.
Only the square local test list depends on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantFamily (regular boundedEntries paired subst_regular subst_boundedEntries subst_paired)
open RationalFillingAction (independent small product integralInputs subst_independent subst_small
  subst_product subst_integralInputs)
open RationalFullRankSolver (tested subst_tested allTested)
open RationalLocalLattice (rowBasis row_basis_full row_basis_integral)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalReferenceGram (count subst_count)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeRoom (S q c m N J U W B : PTm n) :=
  lt c (tableSize S) ⋏ le one (length (familyAt S q c)) ⋏
  le (q*q) U ⋏ le J U ⋏ le m U ⋏ le one U ⋏
  le (m*N + heightTotal S c) W ⋏ le (pw U (num 6*W)) B

def classInputs (p S q c A X C T m N J : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  let Y := byColour S A
  independent D Y d ⋏ small D Y d J ⋏ regular X m N ⋏ boundedEntries X m N J ⋏
  independent D C d ⋏ regular T m N ⋏ integralInputs p D (product D C Y d) d ⋏ paired p T X m N

def listInputs (p S q c A X C T m N J r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    classInputs (Syn.shift p) (Syn.shift S) (Syn.shift q) (Syn.shift c)
      (entry (Syn.shift A) (var 0)) (entry (Syn.shift X) (var 0))
      (entry (Syn.shift C) (var 0)) (entry (Syn.shift T) (var 0))
      (Syn.shift m) (Syn.shift N) (Syn.shift J))

ipra_subst degreeRoom [subst_tableSize,subst_length,subst_familyAt,subst_heightTotal]
ipra_subst classInputs [subst_cellDiagram,subst_columns,subst_byColour,subst_independent,subst_small,
  subst_regular,subst_boundedEntries,subst_integralInputs,subst_product,subst_paired]
ipra_subst listInputs [Syn.shift_subst,Syn.subst_shift,subst_classInputs,subst_entry]

variable {p S q c A X C T m N J U W B r i : PTm n}

theorem list_inputs_at (h : Γ ⊢[PRAAx] listInputs p S q c A X C T m N J r)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] classInputs p S q c (entry A i) (entry X i) (entry C i) (entry T i) m N J := by
  ipra_elim h at i with [hi] using [listInputs,subst_classInputs,subst_entry]

theorem tested_twist (hp : Γ ⊢[PRAAx] prime p)
    (room : Γ ⊢[PRAAx] degreeRoom S q c m N J U W B)
    (h : Γ ⊢[PRAAx] classInputs p S q c A X C T m N J) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let L := rowBasis p (twistedTest D d C T m N) (retainedFillingCount D d) k
    Γ ⊢[PRAAx] tested p (metric D d) (twistedBasis S q c A X m N) L k (natCode B) := by
  intro D d k L
  unfold degreeRoom at room
  dsimp only [classInputs] at h
  ipra_rcases room as ⟨hc,ht,hq,hJ,hm,hU,hw,hB⟩
  ipra_rcases h as ⟨rank,bound,reg,size,rankC,regT,fibres,dets⟩
  have t := twisted_test_full S q c C T m N hc ht rankC regT
  have a := short_twisted_bound S q c hc ht A X m N J U W B hq hJ hm hU hw hB C T hp
    rank bound reg size fibres dets
  exact .andI a.andE₁ (.andI (row_basis_full hp t)
    (.andI a.andE₂.andE₁ (row_basis_integral hp t a.andE₂.andE₂)))

theorem tested_list (hp : Γ ⊢[PRAAx] prime p)
    (room : Γ ⊢[PRAAx] degreeRoom S q c m N J U W B)
    (h : Γ ⊢[PRAAx] listInputs p S q c A X C T m N J r) :
    let D := cellDiagram S q c
    let d := columns S
    Γ ⊢[PRAAx] allTested p (metricList D d r) (basisList S q c A X m N r)
      (testList p D d C T m N r) (count D d) r (natCode B) := by
  dsimp only
  unfold allTested
  ipra_enter [hi] with [hp,room,h] using [subst_tested,subst_prime,subst_degreeRoom,subst_listInputs,
    subst_entry,subst_basisList,subst_testList,subst_metricList,subst_cellDiagram,subst_columns,
    subst_count,subst_natCode]
  ipra_scope i sh Δ shifting [p,S,q,c,A,X,C,T,m,N]
  let D := cellDiagram S' q' c'
  let d := columns S'
  ipra_rw [metricList_at D d hi,basisList_at S' q' c' A' X' m' N' hi,
    testList_at p' D d C' T' m' N' hi] using [subst_tested]
  exact tested_twist hp room (list_inputs_at h hi)

#print axioms tested_twist
#print axioms tested_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
