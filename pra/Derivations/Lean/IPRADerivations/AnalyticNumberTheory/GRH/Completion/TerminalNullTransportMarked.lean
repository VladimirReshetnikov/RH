import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransportSelectors

/-! Per-height matrices preserving the selected determinants produce
the same substituted polynomial filling on every valid marked row. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (columnCount)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceFamilyTable (profile horizon)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured)
open private marking_heights from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_transport_directions (p F V H W X D U S r c q P C i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C)
    (hi : Γ ⊢[PRAAx] lt i C)
    (same : Γ ⊢[PRAAx] selectorsPreserved p F V H W X q (horizon S)) :
    let d := columnCount (profile S r c)
    let A := entry (diagramPolynomials D P d C) i
    let R := markedSourceRows D P U d i
    Γ ⊢[PRAAx] variableDirectionProduct p F V H W A R d ≐ directionProduct p F V H X A R d := by
  intro d A R
  have shape := valid.andE₂.andE₂.andE₁
  have colour := diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ shape
    valid.andE₂.andE₂.andE₂.andE₂ marking hi
  exact transport_direction_product p F V H W X A R _ _ q _ d same colour
    (marking_heights D U S r c P C i shape hi)

theorem marked_transport_product (p F V H J b W D U S r c q P C i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C)
    (hi : Γ ⊢[PRAAx] lt i C)
    (same : Γ ⊢[PRAAx] selectorsPreserved p F V H W
      (kroneckerRows p J b F q (horizon S) zero) q (horizon S)) :
    let d := columnCount (profile S r c)
    let A := entry (diagramPolynomials D P d C) i
    let R := markedSourceRows D P U d i
    Γ ⊢[PRAAx] variableDirectionProduct p F V H W A R d ≐ fillingProduct p F V H J A b d :=
  (marked_transport_directions p F V H W _ D U S r c q P C i valid marking hi same).eqTrans
    (marked_direction_product p F V H J b D U S r c q P C i valid marking hi)

#print axioms marked_transport_directions
#print axioms marked_transport_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
