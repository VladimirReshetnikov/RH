import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedInputs
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralSandwich

/-! # Local integrality of a class block

A block may vanish or act through one matrix per colour and a list
of determinant factors. The paired data for a nonzero block records
the colour matrices first, then the determinant matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantFamily (regular subst_regular weight subst_weight transportInputs subst_transportInputs weight_transport)
open RationalFillingAction (independent subst_independent integralInputs product inverse subst_integralInputs subst_product subst_inverse)
open RationalFullRankSolver (leftInverse)
open RationalIntegralSandwich (transport_zero transport_congr)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockStep (p S q c C T G H m N V data : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  let k := count D d
  let A := fstT data
  let X := sndT data
  matEq V (zeroMat k k) k k ⋎
    (matEq V (transfer S q c A (weight X m N)) k k ⋏
      integralInputs p D (product D (product D C (byColour S A) d) (inverse D G d) d) d ⋏
      transportInputs p T X H m N)

ipra_subst blockStep [subst_matEq,subst_zeroMat,subst_transfer,subst_weight,subst_integralInputs,
  subst_product,subst_inverse,subst_byColour,subst_transportInputs,subst_count,subst_cellDiagram,
  subst_columns]

/-- A rectangular local test at each class has independent columns.
No choice of a short basis enters this condition. -/
def testRanks (S q c C T m N r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    independent (cellDiagram (Syn.shift S) (Syn.shift q) (Syn.shift c)) (entry (Syn.shift C) (var 0))
      (columns (Syn.shift S)) ⋏ regular (entry (Syn.shift T) (var 0)) (Syn.shift m) (Syn.shift N))

ipra_subst testRanks [Syn.subst_shift,Syn.shift_subst,subst_independent,subst_regular,
  subst_cellDiagram,subst_entry,subst_columns]

variable {p S q c A X C T G H m N J V data i r : PTm n}

theorem test_ranks_at (h : Γ ⊢[PRAAx] testRanks S q c C T m N r) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] independent (cellDiagram S q c) (entry C i) (columns S) ⋏ regular (entry T i) m N := by
  ipra_elim h at i with [hi] using [testRanks,subst_independent,subst_regular,subst_entry,
    subst_cellDiagram,subst_columns]

theorem ranks_of_inputs (h : Γ ⊢[PRAAx] listInputs p S q c A X C T m N J r) :
    Γ ⊢[PRAAx] testRanks S q c C T m N r := by
  unfold testRanks
  ipra_enter [hi] with [h] using [subst_listInputs,subst_independent,subst_regular,subst_entry,
    subst_cellDiagram,subst_columns]
  have a := (list_inputs_at h hi).andE₂.andE₂.andE₂.andE₂
  exact .andI a.andE₁ a.andE₂.andE₁

theorem block_step_integral (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (left : Γ ⊢[PRAAx] independent (cellDiagram S q c) C (columns S) ⋏ regular T m N)
    (right : Γ ⊢[PRAAx] independent (cellDiagram S q c) G (columns S) ⋏ regular H m N)
    (h : Γ ⊢[PRAAx] blockStep p S q c C T G H m N V data) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let F := testCoordinates p D d C T m N
    let L := testCoordinates p D d G H m N
    Γ ⊢[PRAAx] integralRect p (matMul (matMul F V k k k) (leftInverse L k k) k k k) k k := by
  intro D d k F L
  dsimp only [blockStep] at h
  ipra_cases h as [hz,act] with [hp,hc,ht,left,right]
  · exact transport_zero hp hz
  · have ratio := weight_transport hp right.andE₂ act.andE₂.andE₂
    exact transport_congr hp act.andE₁
      (class_transport S q c hc ht _ _ _ _ _ _ _ _ hp left.andE₁ left.andE₂
        right.andE₁ right.andE₂ act.andE₂.andE₁ ratio)

#print axioms ranks_of_inputs
#print axioms block_step_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
