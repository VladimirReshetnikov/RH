import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionColumns

/-! Every selected column in a marked source has its global rows in
range. Its height is read from the original shape, independent of
the family member and of the marking. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (columnCount input_column_count)
open TerminalDiagramRadix (marked_column_height)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceFamilyTable (profile horizon)
open TerminalSourceFamilyRowBounds (tableRowHeight)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured)
open SourceCoefficientReductionUniqueColumnSums (table_height_le)
open private diagram_height from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (D U S r c m P C i j : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c m)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C)
    (hi : Γ ⊢[PRAAx] lt i C) (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c)))

include valid hi hj

theorem marked_selector_height :
    let d := columnCount (profile S r c)
    let A := entry (diagramPolynomials D P d C) i
    Γ ⊢[PRAAx] sndT (entry A j) ≐ tableRowHeight S c j := by
  have live := lt_congr (.eqRefl j) (input_column_count _ _ _ _ _) hj
  exact (marked_column_height D P _ C i j hi hj).eqTrans
    (diagram_height D U S r c j valid.andE₂.andE₂.andE₁ live)

include marking

theorem marked_selector_range :
    let d := columnCount (profile S r c)
    let A := entry (diagramPolynomials D P d C) i
    let R := markedSourceRows D P U d i
    let h := sndT (entry A j)
    Γ ⊢[PRAAx] selectorRange (entry R j) h m ⋏ le h (horizon S) := by
  have colour := diagram_row_coloured D P U S r c m C i valid.andE₂.andE₁ valid.andE₂.andE₂.andE₁
    valid.andE₂.andE₂.andE₂.andE₂ marking hi
  have live := lt_congr (.eqRefl j) (input_column_count _ _ _ _ _) hj
  exact .andI (coloured_selector_range _ _ _ _ _ _ j colour hj)
    (le_congr (marked_selector_height D U S r c m P C i j valid hi hj).eqSymm
      (.eqRefl _) (table_height_le S c j live))

#print axioms marked_selector_height
#print axioms marked_selector_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
