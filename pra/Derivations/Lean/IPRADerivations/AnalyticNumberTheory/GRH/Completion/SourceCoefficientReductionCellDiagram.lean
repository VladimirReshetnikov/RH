import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionFibre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInvariant

/-!
# The diagram of a cell of the family table as a primitive recursive term

`cellDiagram S q c` is the diagram code of the cell with row count `q` and height ordinal `c` of
the family table of the packed shape `S`, and `cellFibres S q` is its fibre table. Column `j` of the
diagram has

* dimension `fibreSize S q j`, the number of rows below `q` with the colour of the column;
* height `tableRowHeight S c j`, the height decoded from `c`;
* the label matrix whose cell `(r, k)` is the pair of the `r`-th row of the fibre and `k`;
* the initial ordinals as row and column selectors.

Both terms depend only on `S`, `q`, `c`. The label of a variable is the pair of its global row and
its column ordinal, so the same variable has the same label in every cell.

Proved, for arbitrary terms in an arbitrary context:

* the readbacks `cell_dimension_at`, `cell_height_at`, `cell_label_at`, `cell_selector_at`,
  `cell_fibres_at`;
* `cell_inputs_valid`: if `c` is in the table and no column is taller than its fibre (`cellFits`),
  the cell diagram and its fibre table satisfy
  `SourceCoefficientReductionInvariant.sourceInputsValid`. The four structural conjuncts
  (`cell_diagram_shape`, `cell_fibre_complete`, `cell_fibre_sound` and, under `cellFits`,
  `cell_filling_valid`) are theorems about the term, not hypotheses on a supplied diagram.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCellDiagram

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarData scalarFields scalar_fields_at)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionFibre
  (fibreSize subst_fibreSize fibreRows subst_fibreRows fibre_row_below fibre_row_colour fibre_row_listed)
open SourceCoefficientReductionInvariant
  (columnFibreSound subst_columnFibreSound sourceFibreSound sourceInputsValid)
open TerminalBorderingColumns (columnCount subst_columnCount heightAt subst_heightAt input_column_count
  input_height_at)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingMarkedPairedRows (originalSourcePairs subst_originalSourcePairs initialColumns
  subst_initialColumns)
open TerminalFillingMinorAction (selectionIn subst_selectionIn)
open TerminalFillingProductAction
  (columnData subst_columnData dimension subst_dimension height subst_height fillingValid columnValid
    subst_columnValid)
open TerminalSourceColourCoverage (sourceFibreComplete columnFibreComplete subst_columnFibreComplete)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight)
open TerminalSourceFamilyTable
  (tableSize profile subst_profile columns subst_columns rowColours subst_rowColours columnColours
    subst_columnColours)
open TerminalSourceRawBranchLayout (tableDiagramShape)
open TerminalSourceRawFibreMarking (fibreRepresentative subst_fibreRepresentative
  fibre_representative_of_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The terms -/

/-- The entry program of `cellFibres`. -/
def cellFibresBody : PTm 2 := fibreRows (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The fibre table of the cells with row count `q`: for each column, the increasing list of the
rows below `q` with its colour. -/
def cellFibres (S q : PTm n) : PTm n := sequence cellFibresBody (columns S) (pairT S q)

ipra_subst cellFibres [subst_sequence, subst_columns, subst_pairT]

theorem cell_fibres_body_at (S q j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellFibresBody j (pairT S q) ≐ fibreRows S q j := by
  simp only [cellFibresBody, inst2, subst_fibreRows, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (fibreRows (var 0) (var 1) (var 2) : PTm 3) with [fst_pair S q, snd_pair S q, .eqRefl j]
    using [subst_fibreRows]

theorem cell_fibres_at (S q j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (cellFibres S q) j ≐ fibreRows S q j :=
  (sequence_decode cellFibresBody hj).eqTrans (cell_fibres_body_at S q j)

/-- The cell program of `labelMatrix`. -/
def labelBody : PTm 3 := pairT (entry (var 2) (var 0)) (var 1)

/-- The square label matrix of a fibre word: cell `(r, k)` is the pair of the `r`-th row and `k`. -/
def labelMatrix (V m : PTm n) : PTm n := table labelBody m m V

ipra_subst labelMatrix [subst_table]

theorem label_matrix_at (V m r k : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (labelMatrix V m) r k ≐ pairT (entry V r) k := by
  simpa only [labelMatrix, labelBody, subst_pairT, subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup labelBody m m V r k hr hk

/-- The word of the first `h` ordinals. -/
def prefixWord (h : PTm n) : PTm n := sequence (var 0) h zero

ipra_subst prefixWord [subst_sequence]

theorem prefix_word_at (h i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (prefixWord h) i ≐ i := by
  simpa [prefixWord, inst2] using sequence_decode (var 0) (x := (zero : PTm n)) hi

/-- Column `j` of the diagram of the cell `(q, c)`. -/
def cellColumn (S q c j : PTm n) : PTm n :=
  columnData (labelMatrix (fibreRows S q j) (fibreSize S q j)) zero
    (prefixWord (tableRowHeight S c j)) (prefixWord (tableRowHeight S c j))
    (fibreSize S q j) (tableRowHeight S c j)

ipra_subst cellColumn [subst_columnData, subst_labelMatrix, subst_fibreRows, subst_fibreSize,
  subst_prefixWord, subst_tableRowHeight]

/-- The entry program of `cellDiagram`. -/
def cellColumnBody : PTm 2 :=
  cellColumn (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The diagram code of the cell with row count `q` and height ordinal `c`. -/
def cellDiagram (S q c : PTm n) : PTm n := sequence cellColumnBody (columns S) (pairT S (pairT q c))

ipra_subst cellDiagram [subst_sequence, subst_columns, subst_pairT]

theorem cell_column_body_at (S q c j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellColumnBody j (pairT S (pairT q c)) ≐ cellColumn S q c j := by
  simp only [cellColumnBody, inst2, subst_cellColumn, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) S (pairT q c)
  ipra_congr (cellColumn (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair S (pairT q c), tail.fstE, tail.sndE, .eqRefl j] using [subst_cellColumn]

theorem cell_diagram_at (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (cellDiagram S q c) j ≐ cellColumn S q c j :=
  (sequence_decode cellColumnBody hj).eqTrans (cell_column_body_at S q c j)

/-! ## Readbacks -/

private theorem cell_shape_at (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] sndT (entry (cellDiagram S q c) j) ≐ pairT (fibreSize S q j) (tableRowHeight S c j) :=
  (congrSnd (cell_diagram_at S q c j hj)).eqTrans (snd_pair _ _)

/-- The dimension of a column of the cell diagram is the size of its fibre. -/
theorem cell_dimension_at (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] dimension (entry (cellDiagram S q c) j) ≐ fibreSize S q j :=
  (cell_shape_at S q c j hj).fstE

/-- The height of a column of the cell diagram is the height decoded from the height ordinal. -/
theorem cell_height_at (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] height (entry (cellDiagram S q c) j) ≐ tableRowHeight S c j :=
  (cell_shape_at S q c j hj).sndE

/-- The four stored fields of a column: label matrix, zero, row selector, column selector. -/
theorem cell_field_at (S q c j : PTm n) (i : Fin 4) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (cellDiagram S q c) j)) i ≐
      (![labelMatrix (fibreRows S q j) (fibreSize S q j), zero, prefixWord (tableRowHeight S c j),
        prefixWord (tableRowHeight S c j)] : Fin 4 → PTm n) i := by
  have data : Γ ⊢[PRAAx] fstT (entry (cellDiagram S q c) j) ≐
      scalarData (labelMatrix (fibreRows S q j) (fibreSize S q j)) zero
        (prefixWord (tableRowHeight S c j)) (prefixWord (tableRowHeight S c j)) :=
    (congrFst (cell_diagram_at S q c j hj)).eqTrans (fst_pair _ _)
  refine Prf.eqTrans ?_ (scalar_fields_at _ _ _ _ i)
  ipra_congr (scalarFields (var 0) i : PTm 1) with [data]

/-- A label of the cell diagram is the pair of the global row of the fibre and the column ordinal. -/
theorem cell_label_at (S q c j r k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hr : Γ ⊢[PRAAx] lt r (fibreSize S q j)) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] cell (scalarFields (fstT (entry (cellDiagram S q c) j)) 0) r k ≐
      pairT (entry (fibreRows S q j) r) k :=
  (entry_congr (entry_congr (cell_field_at S q c j 0 hj) (.eqRefl r)) (.eqRefl k)).eqTrans
    (label_matrix_at _ _ r k hr hk)

/-- Both selectors of a column of the cell diagram read the initial ordinals. -/
theorem cell_selector_at (S q c j i : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hi : Γ ⊢[PRAAx] lt i (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] (entry (scalarFields (fstT (entry (cellDiagram S q c) j)) 2) i ≐ i) ⋏
      (entry (scalarFields (fstT (entry (cellDiagram S q c) j)) 3) i ≐ i) :=
  .andI ((entry_congr (cell_field_at S q c j 2 hj) (.eqRefl i)).eqTrans (prefix_word_at _ i hi))
    ((entry_congr (cell_field_at S q c j 3 hj) (.eqRefl i)).eqTrans (prefix_word_at _ i hi))

/-! ## The structural certificates of the cell diagram -/

private theorem label_matrix_paired (V m : PTm n) : Γ ⊢[PRAAx] pairedPrefix (labelMatrix V m) V m := by
  show Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
    cell (Syn.shift (Syn.shift (labelMatrix V m))) (Syn.shift (var 0)) (var 0) ≐
      pairT (entry (Syn.shift (Syn.shift V)) (Syn.shift (var 0))) (var 0)))
  ipra_enter [hr, hk] using [subst_labelMatrix]
  exact label_matrix_at _ _ _ _ hr hk

private theorem prefix_word_initial (h : PTm n) : Γ ⊢[PRAAx] initialColumns (prefixWord h) h := by
  unfold initialColumns
  ipra_enter [hi] using [subst_prefixWord]
  exact prefix_word_at _ _ hi

private theorem prefix_word_selection (h b : PTm n) (hb : Γ ⊢[PRAAx] le h b) :
    Γ ⊢[PRAAx] selectionIn (prefixWord h) h b := by
  unfold selectionIn
  ipra_enter [hi] with [hb] using [subst_prefixWord]
  exact lt_of_lt_of_le (lt_congr (prefix_word_at _ _ hi).eqSymm (.eqRefl _) hi) hb

/-- Each column of the cell diagram carries the paired labels of its fibre and initial column
selectors. -/
theorem cell_source_pairs (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] originalSourcePairs (cellDiagram S q c) (cellFibres S q) j := by
  have paired : Γ ⊢[PRAAx] pairedPrefix (scalarFields (fstT (entry (cellDiagram S q c) j)) 0)
      (entry (cellFibres S q) j) (dimension (entry (cellDiagram S q c) j)) := by
    ipra_eqSubsts (pairedPrefix (var 0) (var 1) (var 2) : Fm PTm 3)
      with [(cell_field_at S q c j 0 hj).eqSymm, (cell_fibres_at S q j hj).eqSymm,
        (cell_dimension_at S q c j hj).eqSymm]
      from label_matrix_paired (fibreRows S q j) (fibreSize S q j) using [subst_pairedPrefix]
  have initial : Γ ⊢[PRAAx] initialColumns (scalarFields (fstT (entry (cellDiagram S q c) j)) 3)
      (height (entry (cellDiagram S q c) j)) := by
    ipra_eqSubsts (initialColumns (var 0) (var 1) : Fm PTm 2)
      with [(cell_field_at S q c j 3 hj).eqSymm, (cell_height_at S q c j hj).eqSymm]
      from prefix_word_initial (tableRowHeight S c j) using [subst_initialColumns]
  exact paired.andI initial

/-- A column that is not taller than its fibre has both selectors in range. -/
theorem cell_column_valid (S q c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (fit : Γ ⊢[PRAAx] le (tableRowHeight S c j) (fibreSize S q j)) :
    Γ ⊢[PRAAx] columnValid (entry (cellDiagram S q c) j) := by
  have base := prefix_word_selection (tableRowHeight S c j) (fibreSize S q j) fit
  have rows : Γ ⊢[PRAAx] selectionIn (scalarFields (fstT (entry (cellDiagram S q c) j)) 2)
      (height (entry (cellDiagram S q c) j)) (dimension (entry (cellDiagram S q c) j)) := by
    ipra_eqSubsts (selectionIn (var 0) (var 1) (var 2) : Fm PTm 3)
      with [(cell_field_at S q c j 2 hj).eqSymm, (cell_height_at S q c j hj).eqSymm,
        (cell_dimension_at S q c j hj).eqSymm] from base using [subst_selectionIn]
  have cols : Γ ⊢[PRAAx] selectionIn (scalarFields (fstT (entry (cellDiagram S q c) j)) 3)
      (height (entry (cellDiagram S q c) j)) (dimension (entry (cellDiagram S q c) j)) := by
    ipra_eqSubsts (selectionIn (var 0) (var 1) (var 2) : Fm PTm 3)
      with [(cell_field_at S q c j 3 hj).eqSymm, (cell_height_at S q c j hj).eqSymm,
        (cell_dimension_at S q c j hj).eqSymm] from base using [subst_selectionIn]
  exact rows.andI cols

/-- A row below the row count with the colour of the column has a representative in the fibre. -/
theorem cell_fibre_representative (S q c j g : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hg : Γ ⊢[PRAAx] lt g q)
    (colour : Γ ⊢[PRAAx] entry (rowColours S) g ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] fibreRepresentative (entry (cellFibres S q) j)
      (dimension (entry (cellDiagram S q c) j)) g := by
  have listed := fibre_row_listed S q j g hg colour
  exact fibre_representative_of_entry _ _ g (fibreSize S g j)
    (lt_congr (.eqRefl _) (cell_dimension_at S q c j hj).eqSymm listed.andE₁)
    ((entry_congr (cell_fibres_at S q j hj) (.eqRefl _)).eqTrans listed.andE₂)

/-- Every local ordinal of a fibre names a row below the row count with the colour of the column. -/
theorem cell_fibre_sound_at (S q c j k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hk : Γ ⊢[PRAAx] lt k (dimension (entry (cellDiagram S q c) j))) :
    Γ ⊢[PRAAx] lt (entry (entry (cellFibres S q) j) k) q ⋏
      (entry (rowColours S) (entry (entry (cellFibres S q) j) k) ≐ entry (columnColours S) j) := by
  have hk' := lt_congr (.eqRefl k) (cell_dimension_at S q c j hj) hk
  have read := entry_congr (cell_fibres_at S q j hj) (.eqRefl k)
  exact .andI (lt_congr read.eqSymm (.eqRefl _) (fibre_row_below S q j k hk'))
    ((entry_congr (.eqRefl _) read).eqTrans (fibre_row_colour S q j k hk'))

/-- No column of the cell is taller than its fibre. -/
def cellFits (S q c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columns S)) ⟶
    le (tableRowHeight (Syn.shift S) (Syn.shift c) (var 0)) (fibreSize (Syn.shift S) (Syn.shift q) (var 0)))

ipra_subst cellFits [subst_up_shift', subst_lt, subst_le, subst_columns, subst_tableRowHeight, subst_fibreSize]

theorem cell_fits_at (S q c j : PTm n) (fits : Γ ⊢[PRAAx] cellFits S q c)
    (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] le (tableRowHeight S c j) (fibreSize S q j) := by
  ipra_elim fits at j with [hj] using [cellFits, subst_tableRowHeight, subst_fibreSize]

/-- The label pairing and the height alignment of the cell diagram, at every profile row. -/
theorem cell_diagram_shape (S r c q : PTm n) :
    Γ ⊢[PRAAx] tableDiagramShape (cellDiagram S q c) (cellFibres S q) (profile S r c) := by
  unfold tableDiagramShape
  ipra_enter [hj] using [subst_cellDiagram, subst_cellFibres, subst_profile, subst_columnCount,
    subst_originalSourcePairs, subst_height, subst_heightAt]
  have hj' := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj
  exact (cell_source_pairs _ _ _ _ hj').andI
    ((cell_height_at _ _ _ _ hj').eqTrans (input_height_at _ _ _ _ _ _).eqSymm)

/-- The fibre table of the cell lists every row below the row count with the matching colour. -/
theorem cell_fibre_complete (S q c : PTm n) :
    Γ ⊢[PRAAx] sourceFibreComplete (cellDiagram S q c) (cellFibres S q) S q := by
  unfold sourceFibreComplete columnFibreComplete
  ipra_enter [hj, hg, colour] using [subst_cellDiagram, subst_cellFibres, subst_fibreRepresentative,
    subst_dimension, subst_rowColours, subst_columnColours, subst_columns]
  exact cell_fibre_representative _ _ _ _ _ hj hg colour

/-- The fibre table of the cell lists only rows below the row count with the matching colour. -/
theorem cell_fibre_sound (S q c : PTm n) :
    Γ ⊢[PRAAx] sourceFibreSound (cellDiagram S q c) (cellFibres S q) S q := by
  unfold sourceFibreSound columnFibreSound
  ipra_enter [hj, hk] using [subst_cellDiagram, subst_cellFibres, subst_dimension, subst_rowColours,
    subst_columnColours, subst_columns]
  exact cell_fibre_sound_at _ _ _ _ _ hj hk

/-- The selections of the cell diagram are in range when no column is taller than its fibre. -/
theorem cell_filling_valid (S r c q : PTm n) (fits : Γ ⊢[PRAAx] cellFits S q c) :
    Γ ⊢[PRAAx] fillingValid (cellDiagram S q c) (columnCount (profile S r c)) := by
  unfold fillingValid
  ipra_enter [hj] with [fits] using [subst_cellDiagram, subst_profile, subst_columnCount, subst_columnValid,
    subst_cellFits]
  have hj' := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj
  exact cell_column_valid _ _ _ _ hj' (cell_fits_at _ _ _ _ fits hj')

/-- The cell diagram and its fibre table satisfy the validity predicate of the source inputs, for
every height ordinal in the table whose columns are not taller than their fibres. -/
theorem cell_inputs_valid (S r c q : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (fits : Γ ⊢[PRAAx] cellFits S q c) :
    Γ ⊢[PRAAx] sourceInputsValid (cellDiagram S q c) (cellFibres S q) S r c q :=
  hc.andI ((cell_filling_valid S r c q fits).andI ((cell_diagram_shape S r c q).andI
    ((cell_fibre_complete S q c).andI (cell_fibre_sound S q c))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCellDiagram
