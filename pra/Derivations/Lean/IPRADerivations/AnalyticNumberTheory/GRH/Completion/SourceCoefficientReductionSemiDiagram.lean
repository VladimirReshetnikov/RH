import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDiagram

/-!
# The column-raising derivations kill every filling row of a valid source diagram

Let `D`, `U`, `S`, `r`, `c`, `q` satisfy the validity predicate
`SourceCoefficientReductionInvariant.sourceInputsValid`, let `d = columnCount (profile S r c)` and
`b = diagramRadix D d`, and let `P` be a list of `C` row selections that lie in the diagram
(`markedRowsValid D P d C`). Row `i < C` of `diagramPolynomials D P d C` is a filling `A`.

Proved, for arbitrary terms in an arbitrary context:

* `diagram_row_coloured`: `A` is coloured
  (`SourceCoefficientReductionSemiFillingSplits.colouredFilling`) by the global row lists
  `markedSourceRows D P U d i`, the row colours `rowColours S`, the column colours `columnColours S`
  and the row count `q`;
* `diagram_row_heights`: the heights of `A` add up to the diagram degree, which is at most the
  predecessor of the diagram radix;
* `diagram_row_killed`: for every colour `τ` and every column ordinal `k`, the column-raising
  derivation over the rows below `q` kills the polynomial of `A` at the diagram radix:

      rowVanishes (columnDerived (fillingPolynomial A b d) (fillingHorizon A b d) b (rowColours S) τ k q)
        (fillingHorizon A b d);

* `increasing_rows_valid`, `increasing_row_killed`: the list `increasingFillings D d` of all
  increasing fillings lies in the diagram, so the statement holds for every row of
  `increasingPolynomials D d`;
* `family_row_killed`: the statement holds for every row of the raw-order marking of the computed
  family `familyAt S q c`.

So every increasing-filling row and every family row satisfies condition (R) of the class of
`SourceCoefficientReductionSemiEuler`. The statements are unconditional under the validity
predicate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiDiagram

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open SourceCoefficientReductionInvariant
  (sourceInputsValid sourceFibreSound subst_sourceFibreSound columnFibreSound subst_columnFibreSound)
open SourceCoefficientReductionPivotDiagram (valid_fibre_coverage)
open SourceCoefficientReductionSemiColumn (rowVanishes columnDerived)
open SourceCoefficientReductionSemiFilling (column_raising_kills_filling)
open SourceCoefficientReductionSemiFillingSplits
  (colouredColumn subst_colouredColumn colouredFilling heightSum)
open SourceCoefficientReductionSemiMinor (colourRows)
open TerminalBorderingColumns (columnCount subst_columnCount input_column_count)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalDiagramRadix (diagramRadix diagramDegree marked_column_height marked_degree_eq)
open TerminalFillingDiagramGrid
  (increasingPolynomials markedRowsValid subst_markedRowsValid marked_rows_at)
open TerminalFillingDiagramRows
  (diagramPolynomials subst_diagramPolynomials diagram_row_at diagramRowValid subst_diagramRowValid
    increasingFillings subst_increasingFillings increasing_filling_at decoded_valid)
open TerminalFillingMarkedPairedRows
  (markedSourceRows subst_markedSourceRows marked_source_rows_at selected_source_row_at
    marked_source_paired_prefix)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingProductAction
  (fillingValid subst_fillingValid height subst_height dimension subst_dimension retainedFillingCount
    subst_retainedFillingCount)
open TerminalSourceFamilyTable
  (profile subst_profile familyAt columns subst_columns rowColours subst_rowColours columnColours
    subst_columnColours)
open TerminalSourceRawBranchLayout (tableDiagramShape subst_tableDiagramShape table_diagram_shape_at)
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The rows of a fibre -/

/-- Read the soundness of the fibre table at a column and a local ordinal. -/
theorem fibre_sound_at (D U S q j a : PTm n) (sound : Γ ⊢[PRAAx] sourceFibreSound D U S q)
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (dimension (entry D j))) :
    Γ ⊢[PRAAx] lt (entry (entry U j) a) q ⋏
      (entry (rowColours S) (entry (entry U j) a) ≐ entry (columnColours S) j) := by
  have col : Γ ⊢[PRAAx] columnFibreSound D U S q j := by
    ipra_elim sound at j with [hj] using [sourceFibreSound, subst_columnFibreSound]
  ipra_elim col at a with [ha] using [columnFibreSound]

/-- A selected global row of a marked row is below the row count and has the colour of its
column. -/
private theorem source_row_fact (D P U S r c q C i j a : PTm n)
    (sound : Γ ⊢[PRAAx] sourceFibreSound D U S q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C)
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c))) (ha : Γ ⊢[PRAAx] lt a (height (entry D j))) :
    Γ ⊢[PRAAx] lt (entry (entry (markedSourceRows D P U (columnCount (profile S r c)) i) j) a) q ⋏
      (entry (rowColours S) (entry (entry (markedSourceRows D P U (columnCount (profile S r c)) i) j) a) ≐
        entry (columnColours S) j) := by
  have range := diagram_row_at D (entry P i) (columnCount (profile S r c)) j
    (marked_rows_at D P (columnCount (profile S r c)) C i marking hi) hj
  have slot := selection_in_at range ha
  have global : Γ ⊢[PRAAx] entry (entry (markedSourceRows D P U (columnCount (profile S r c)) i) j) a ≐
      entry (entry U j) (entry (entry (entry P i) j) a) :=
    (entry_congr (marked_source_rows_at D P U (columnCount (profile S r c)) i j hj) (.eqRefl a)).eqTrans
      (selected_source_row_at (entry U j) (entry (entry P i) j) (height (entry D j)) a ha)
  have fact := fibre_sound_at D U S q j _ sound (lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj) slot
  exact (lt_congr global.eqSymm (.eqRefl q) fact.andE₁).andI
    ((entry_congr (.eqRefl _) global).eqTrans fact.andE₂)

/-! ## A marked row is a coloured filling -/

/-- Column `j` of a row of the selected-variable records of a marking is coloured by its global
rows. -/
theorem diagram_row_column (D P U S r c q C i j : PTm n)
    (fv : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (sound : Γ ⊢[PRAAx] sourceFibreSound D U S q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C)
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c))) :
    Γ ⊢[PRAAx] colouredColumn (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
      (markedSourceRows D P U (columnCount (profile S r c)) i) (rowColours S) (columnColours S) q j := by
  have hA := marked_column_height D P (columnCount (profile S r c)) C i j hi hj
  have pairs := (table_diagram_shape_at D U (profile S r c) j shape hj).andE₁
  have paired : Γ ⊢[PRAAx]
      pairedPrefix (fstT (entry (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i) j))
        (entry (markedSourceRows D P U (columnCount (profile S r c)) i) j) (height (entry D j)) :=
    marked_source_paired_prefix D P U (columnCount (profile S r c)) C i j hi hj fv marking pairs
  have paired' : Γ ⊢[PRAAx]
      pairedPrefix (fstT (entry (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i) j))
        (entry (markedSourceRows D P U (columnCount (profile S r c)) i) j)
        (sndT (entry (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i) j)) := by
    ipra_eqSubsts (pairedPrefix (var 0) (var 1) (var 2) : Fm PTm 3)
      with [.eqRefl _, .eqRefl _, hA.eqSymm] from paired using [subst_pairedPrefix]
  refine paired'.andI ?_
  unfold colourRows
  ipra_enter [ha] with [sound, marking, hi, hj, hA] using [subst_sourceFibreSound, subst_markedRowsValid,
    subst_lt, subst_columnCount, subst_profile, subst_markedSourceRows, subst_rowColours, subst_columnColours,
    subst_diagramPolynomials, subst_height, subst_entry, subst_sndT]
  exact source_row_fact _ _ _ _ _ _ _ _ _ _ (var 0) sound marking hi hj (lt_congr (.eqRefl _) hA ha)

/-- A row of the selected-variable records of a marking that lies in a valid diagram is a coloured
filling. -/
theorem diagram_row_coloured (D P U S r c q C i : PTm n)
    (fv : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (sound : Γ ⊢[PRAAx] sourceFibreSound D U S q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] colouredFilling (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
      (markedSourceRows D P U (columnCount (profile S r c)) i) (rowColours S) (columnColours S) q
      (columnCount (profile S r c)) := by
  unfold colouredFilling
  ipra_enter [hj] with [fv, shape, sound, marking, hi] using [subst_fillingValid, subst_tableDiagramShape,
    subst_sourceFibreSound, subst_markedRowsValid, subst_lt, subst_columnCount, subst_profile,
    subst_colouredColumn, subst_markedSourceRows, subst_rowColours, subst_columnColours,
    subst_diagramPolynomials, subst_entry]
  exact diagram_row_column _ _ _ _ _ _ _ _ _ (var 0) fv shape sound marking hi hj

/-- The heights of a row of the selected-variable records of a marking add up to at most the
predecessor of the diagram radix. -/
theorem diagram_row_heights (D P d C i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] le (heightSum (entry (diagramPolynomials D P d C) i) d) (succ (diagramDegree D d)) :=
  le_congr (marked_degree_eq D P d C i hi).eqSymm (.eqRefl _) (le_succ_self (diagramDegree D d))

/-! ## Condition (R) for the rows of a marking -/

/-- Under the validity predicate, for a list `P` of `C` row selections that lie in the diagram: the
column-raising derivation of every colour `τ` and every column `k`, over the rows below `q`, kills
the polynomial of the row `i < C` at the diagram radix. -/
theorem diagram_row_killed (D U S r c q P C i τ k : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived
        (fillingPolynomial (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (fillingHorizon (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q)
      (fillingHorizon (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))) :=
  column_raising_kills_filling (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
    (markedSourceRows D P U (columnCount (profile S r c)) i) (rowColours S) (columnColours S) q
    (columnCount (profile S r c)) (succ (diagramDegree D (columnCount (profile S r c)))) τ k
    (columnCount (profile S r c))
    (diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ valid.andE₂.andE₂.andE₁
      valid.andE₂.andE₂.andE₂.andE₂ marking hi)
    (diagram_row_heights D P (columnCount (profile S r c)) C i hi) (le_refl _)

/-- The list of all increasing fillings of a diagram with selections in range lies in the
diagram. -/
theorem increasing_rows_valid (D d : PTm n) (fv : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] markedRowsValid D (increasingFillings D d) d (retainedFillingCount D d) := by
  unfold markedRowsValid
  ipra_enter [hi] with [fv] using [subst_fillingValid, subst_increasingFillings, subst_retainedFillingCount,
    subst_diagramRowValid, subst_entry]
  ipra_eqSubsts (diagramRowValid (var 0) (var 1) (var 2) : Fm PTm 3)
    with [.eqRefl _, (increasing_filling_at _ _ (var 0) hi).eqSymm, .eqRefl _]
    from decoded_valid _ _ (var 0) fv using [subst_diagramRowValid]

/-- Under the validity predicate, the column-raising derivations kill the polynomial of every
increasing filling of the diagram, at the diagram radix. -/
theorem increasing_row_killed (D U S r c q i τ k : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (columnCount (profile S r c)))) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived
        (fillingPolynomial (entry (increasingPolynomials D (columnCount (profile S r c))) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (fillingHorizon (entry (increasingPolynomials D (columnCount (profile S r c))) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q)
      (fillingHorizon (entry (increasingPolynomials D (columnCount (profile S r c))) i)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))) :=
  diagram_row_killed D U S r c q (increasingFillings D (columnCount (profile S r c)))
    (retainedFillingCount D (columnCount (profile S r c))) i τ k valid
    (increasing_rows_valid D (columnCount (profile S r c)) valid.andE₂.andE₁) hi

/-- Under the validity predicate, the column-raising derivations kill the polynomial of every row
of the raw-order marking of the computed family, at the diagram radix. -/
theorem family_row_killed (D U S r c q i τ k : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S q c))) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived
        (fillingPolynomial
          (entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
            (columnCount (profile S r c)) (length (familyAt S q c))) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (fillingHorizon
          (entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
            (columnCount (profile S r c)) (length (familyAt S q c))) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q)
      (fillingHorizon
        (entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
          (columnCount (profile S r c)) (length (familyAt S q c))) i)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))) :=
  diagram_row_killed D U S r c q (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
    (length (familyAt S q c)) i τ k valid
    (raw_fibre_marking_valid D U (familyAt S q c) (columnCount (profile S r c))
      (valid_fibre_coverage D U S r c q valid)) hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiDiagram
