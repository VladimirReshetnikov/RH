import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

/-! The marked source diagram supplies the global row selectors,
the height bound and the degree bound for the actual diagram radix.
No additional condition on the support of the polynomial is used. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix diagramDegree)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalFillingTraceLabelCounts (traceHeightSum full_trace_height_sum degreeCounts)
open TerminalSourceFamilyTable (profile horizon)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured diagram_row_heights)
open HeckeColengthResidueUnitSearch (coordinateVector)
open private marking_heights from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (D U S r c q P C i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C)
    (hi : Γ ⊢[PRAAx] lt i C)

include valid marking hi

theorem marked_direction_labels :
    let d := columnCount (profile S r c)
    let F := entry (diagramPolynomials D P d C) i
    Γ ⊢[PRAAx] columnsLabelRange F d (directionStride q (horizon S)) ⋏
      le (traceHeightSum F d d) (succ (diagramDegree D d)) := by
  intro d F
  have shape := valid.andE₂.andE₂.andE₁
  have colour := diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ shape
    valid.andE₂.andE₂.andE₂.andE₂ marking hi
  exact .andI (coloured_direction_labels _ _ _ _ _ _ _ colour (marking_heights D U S r c P C i shape hi))
    (le_congr (full_trace_height_sum F d).eqSymm (.eqRefl _) (diagram_row_heights D P d C i hi))

theorem marked_direction_cell (p J b L j a k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c))) :
    let d := columnCount (profile S r c)
    let F := entry (diagramPolynomials D P d C) i
    let R := markedSourceRows D P U d i
    (Γ ⊢[PRAAx] lt a (sndT (entry F j))) → (Γ ⊢[PRAAx] lt k (sndT (entry F j))) →
    (Γ ⊢[PRAAx] cell (kroneckerRows p J b L q (horizon S) zero) k (entry (entry R j) a) ≐
      coordinateVector L (kroneckerWeight p J b (cell (fstT (entry F j)) a k))) := by
  intro d F R ha hk
  have shape := valid.andE₂.andE₂.andE₁
  have colour := diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ shape
    valid.andE₂.andE₂.andE₂.andE₂ marking hi
  exact coloured_direction_cell p J b L F R _ _ q _ d j a k colour
    (marking_heights D U S r c P C i shape hi) hj ha hk

theorem marked_kronecker (p J L j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let d := columnCount (profile S r c)
    let F := entry (diagramPolynomials D P d C) i
    let b := diagramRadix D d
    let N := directionStride q (horizon S)
    (Γ ⊢[PRAAx] le (pw p J * pw b N) L) → (Γ ⊢[PRAAx] coefficientSupported F b d j) →
    (Γ ⊢[PRAAx] (kroneckerExponent p J b (degreeCounts b j N) N ≐ pw p J*j) ⋏ lt (pw p J*j) L) := by
  intro d F b N hL support
  have data := marked_direction_labels D U S r c q P C i valid marking hi
  exact supported_kronecker p J L F d (succ (diagramDegree D d)) N j hp hL support data.andE₁ data.andE₂

#print axioms marked_direction_labels
#print axioms marked_direction_cell
#print axioms marked_kronecker

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
