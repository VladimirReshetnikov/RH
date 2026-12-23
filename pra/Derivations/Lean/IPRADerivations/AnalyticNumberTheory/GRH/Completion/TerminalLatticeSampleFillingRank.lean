import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePolynomialDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaRowsFilling

/-! # Removing the filling from the rank test on the original table

Use the same packet and polynomial width as the corrected Gram
calculation. At an occupied cell, the reference matrix is already
known to have a left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalFullRankSolver (fullColumns)
open RationalMatrixAlgebra (identityMat)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalReferenceGram (count full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L r : PTm 1)

def unfilled : Data 1 :=
  { a with filling := identityMat a.coordinates, rows := a.coordinates }

theorem coefficient_rank_of_unfilled
    (hm : Γ ⊢[PRAAx] le one a.degree) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hN : Γ ⊢[PRAAx] le one a.coordinates)
    (hf : Γ ⊢[PRAAx] fullColumns a.filling a.rows a.coordinates)
    (raw : Γ ⊢[PRAAx] coefficientRank (unfilled a) L r) :
    Γ ⊢[PRAAx] coefficientRank a L r :=
  TerminalThetaRows.regular_of_filling a.generator a.degree a.filling
    (algebraic L a.degree a.original a.classes a.coordinates a.columns a.group a.support r)
    (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support hm hb hN hf raw

theorem coefficient_rank_of_cell (S q c : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    let b := {a with filling := TerminalReferenceGram.selected D d, rows := retainedFillingCount D d, coordinates := count D d}
    (Γ ⊢[PRAAx] le one b.coordinates) →
    (Γ ⊢[PRAAx] coefficientRank (unfilled b) L r) →
    (Γ ⊢[PRAAx] coefficientRank b L r) := by
  intro D d b hN raw
  have full := full_of_cell S q c hc ht
  exact coefficient_rank_of_unfilled b L r hm (le_trans hN full.andE₁) hN full.andE₂.andE₂ raw

#print axioms coefficient_rank_of_unfilled
#print axioms coefficient_rank_of_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
