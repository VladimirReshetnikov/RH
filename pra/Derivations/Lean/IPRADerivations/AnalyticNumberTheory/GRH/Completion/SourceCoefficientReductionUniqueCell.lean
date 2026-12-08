import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInputs

/-!
# The marking search succeeds on the cells of the source family table

`SourceCoefficientReductionUniqueSource.source_search_result` derives the original marking-search
result from the validity predicate `sourceInputsValid`. This module supplies that predicate.

* `cell_search_result`, `cell_search_result_closed`: for a shape `S`, a height ordinal `c` in the
  table and a row count `q` such that no column of the cell is taller than its colour fibre, the
  search succeeds on the diagram `cellDiagram S q c` computed from these numbers. The shape, the
  ordinal and the row count are free variables; the last hypothesis is a bounded formula.
* `original_search_result`: the search succeeds on the code of a certified host diagram, at
  numerals. The fixed-numeral theorem of the library has the same conclusion; here it is an
  instance of the uniform derivation, which shows that the uniform theorem is not vacuous.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueCell

open_ipra
open SourceCoefficientReductionCellDiagram (cellDiagram cellFits cell_inputs_valid)
open SourceCoefficientReductionInputs (original_source_inputs_valid)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionUniqueSource (source_search_result)
open TerminalBorderingColumns (columnCount)
open TerminalSourceDiagram (PrefixDiagram sourceDiagramCode)
open TerminalSourceDiagramComputedRows (CertifiedProfile)
open TerminalSourceFamilyShapeReading (packedShape packedHeight)
open TerminalSourceFamilyTable (profile tableSize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original marking search succeeds on the diagram of every cell of the family table whose
columns fit into their colour fibres. -/
theorem cell_search_result (S r c q : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (fits : Γ ⊢[PRAAx] cellFits S q c) :
    Γ ⊢[PRAAx] searchResult (cellDiagram S q c) (columnCount (profile S r c)) :=
  source_search_result _ _ S r c q (cell_inputs_valid S r c q hc fits)

/-- The same as one closed derivation, with the shape, the profile row, the height ordinal and the
row count quantified in the object language. -/
theorem cell_search_result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (lt (var 2) (tableSize (var 0)) ⟶ cellFits (var 0) (var 3) (var 2) ⟶
      searchResult (cellDiagram (var 0) (var 3) (var 2)) (columnCount (profile (var 0) (var 1) (var 2)))) :=
  closeUniv 4 (.impI (.impI (cell_search_result _ _ _ _ Prf.hyp1 Prf.hyp0)))

variable {Row Colour : Type} {l m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour l m colour colourAt}

/-- The instance of the uniform theorem at the code of a certified host diagram. -/
theorem original_search_result (B : CertifiedProfile A) (r : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] searchResult (sourceDiagramCode A)
      (columnCount (profile (packedShape B.shape) (num r) (packedHeight B.shape B.heights))) :=
  source_search_result _ _ _ _ _ _ (original_source_inputs_valid B r)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueCell
