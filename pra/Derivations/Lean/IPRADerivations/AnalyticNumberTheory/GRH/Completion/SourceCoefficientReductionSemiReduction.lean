import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiDiagram

/-!
# The marking search from uniqueness in the class of semi-invariant rows

For source inputs `D`, `U`, `S`, `r`, `c`, `q` let `d = columnCount (profile S r c)`,
`F = familyAt S q c`, `P = rawFibreMarking D U F d`, `N = length F`, `b = diagramRadix D d`,
`H = markedHorizon D P d N`, `R = retainedFillingCount D d`, and

* `M = increasingTable D P d N`, the coefficient table of the increasing fillings;
* `B = markedTable D P d N`, the coefficient table of the family;
* `Û = integerTable (markedInverse D P d N Pv) (H + 1) N` with `Pv = pivotColumns S b q c`, the
  triangular right inverse of `B` on the pivot degrees.

`sourceUniqueness D U S r c q` is the formula
`SourceCoefficientReductionSemiClass.uniqueness H b (rowColours S) q M B R N Û`: every coefficient
buffer `X` of horizon `H` that

* has its support in the union of the supports of the rows of `M` and of `B` (condition (S)),
* is killed by the column-raising derivations `E^τ_k` of the colours `τ` of the rows below `q` and
  the columns `k ≤ H` (condition (R)), and
* is annihilated by `Û`: `Σ_{c ≤ H} X[c] · Û[c][s] = 0` for every `s < N`,

is null: all its coefficients up to `H` are zero as Gaussian rationals. The column `s` of `Û` is the
coordinate functional of the family row `s` (`B · Û` is the identity) and is supported on the pivot
degrees.

Proved, for arbitrary terms in an arbitrary context, under the validity predicate
`sourceInputsValid D U S r c q`:

* `increasing_table_killed`, `marked_table_killed`: the column-raising derivations of all colours
  and all columns kill the buffer of every row of `M` and of every row of `B`;
* `increasing_row_in_class`, `family_row_in_class`: the buffer of every row of `M` and of every row
  of `B` is in the class `semiClass`;
* `expansion_rows_of_source_uniqueness`: `sourceUniqueness` gives the per-row statement
  `expansionRows M B R (H + 1) N`;
* `search_result_of_uniqueness`: `sourceUniqueness` gives the original search result
  `searchResult D d`.

`sourceUniqueness` is the only hypothesis besides validity. It is not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiReduction

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open SourceCoefficientReductionCertificate (increasingTable subst_increasingTable pivot_triangular_of_identity)
open SourceCoefficientReductionExpansionRows (expansionRows search_result_of_row_expansions)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap
  (markedHorizon subst_markedHorizon markedTable subst_markedTable markedInverse marked_right_inverse)
open SourceCoefficientReductionPivotDiagram (valid_fibre_coverage)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid pivotColumns raw_pivot_identity)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionSemiClass
  (uniqueness semiClass raisedClass raisedAt left_row_supported right_row_supported)
open SourceCoefficientReductionSemiColumn
  (rowVanishes subst_rowVanishes columnDerived columnData subst_columnData colourBody labelBody)
open SourceCoefficientReductionSemiDerivation (derivedRow subst_derivedRow)
open SourceCoefficientReductionSemiDiagram (diagram_row_killed increasing_rows_valid)
open SourceCoefficientReductionSemiResidual
  (tableKilled subst_tableKilled tableKilledAt table_killed_at expansion_rows_of_uniqueness)
open SourceCoefficientReductionSemiRowBuffer
  (rowBuffer subst_rowBuffer row_buffer_inside row_buffer_outside sameCoefficients derived_of_agreement)
open SourceCoefficientReductionSemiSpan (rowsKilled rows_killed_at)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials increasingFillings)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon)
open TerminalFillingPolynomialRows
  (coefficientTable subst_coefficientTable coefficient_table_at degree_le_common_left degree_le_common_right)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCoefficientCertificate (integerTable)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable (profile subst_profile familyAt rowColours subst_rowColours)
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

/-! ## A row of a coefficient table and its polynomial -/

private theorem agreement_at (F b d C H i x : PTm n) (hi : Γ ⊢[PRAAx] lt i C)
    (hH : Γ ⊢[PRAAx] le (fillingHorizon (entry F i) b d) H) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial (entry F i) b d) (fillingHorizon (entry F i) b d) x ≐
      exponentCoefficient (rowBuffer (coefficientTable F b d C H) i H) H x := by
  refine .orE (lt_or_le H x) ?_ ?_
  · exact (exponent_outside _ _ x (lt_of_le_of_lt hH.wk Prf.hyp0)).eqTrans
      (row_buffer_outside _ i H x Prf.hyp0).eqSymm
  · exact ((row_buffer_inside _ i H x Prf.hyp0).eqTrans
      (coefficient_table_at F b d C H i x hi.wk Prf.hyp0)).eqSymm

/-- The buffer of a row of a coefficient table has the coefficients of the polynomial of the row,
if the horizon of the polynomial is at most the horizon of the table. -/
theorem table_row_agreement (F b d C H i : PTm n) (hi : Γ ⊢[PRAAx] lt i C)
    (hH : Γ ⊢[PRAAx] le (fillingHorizon (entry F i) b d) H) :
    Γ ⊢[PRAAx] sameCoefficients (fillingPolynomial (entry F i) b d) (fillingHorizon (entry F i) b d)
      (rowBuffer (coefficientTable F b d C H) i H) H := by
  unfold sameCoefficients
  ipra_enter with [hi, hH] using [subst_fillingPolynomial, subst_fillingHorizon, subst_rowBuffer,
    subst_coefficientTable, subst_entry, subst_lt, subst_le]
  exact agreement_at _ _ _ _ _ _ (var 0) hi hH

/-- Under the validity predicate, for a list `P` of `C` row selections that lie in the diagram: the
column-raising derivations kill the buffer of the row `i < C` of the coefficient table of the list,
at every horizon that is at least the horizon of the polynomial of the row. -/
theorem marking_row_killed (D U S r c q P C H i τ k : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C)
    (hH : Γ ⊢[PRAAx] le (fillingHorizon (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
      (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))) H) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived
        (rowBuffer (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H) i H) H
        (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q) H :=
  derived_of_agreement colourBody labelBody shiftBody _ _ _ H (diagramRadix D (columnCount (profile S r c)))
    (columnData (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k) q
    (table_row_agreement (diagramPolynomials D P (columnCount (profile S r c)) C)
      (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H i hi hH)
    (diagram_row_killed D U S r c q P C i τ k valid marking hi)

/-! ## The two coefficient tables -/

/-- Under the validity predicate, the column-raising derivations of all colours and all columns
kill the buffer of every row of the coefficient table of the increasing fillings. -/
theorem increasing_table_killed (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] tableKilled
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
      (retainedFillingCount D (columnCount (profile S r c))) := by
  unfold tableKilled tableKilledAt rowsKilled
  ipra_enter [hi] with [valid] using [subst_sourceInputsValid, subst_increasingTable, subst_markedHorizon,
    subst_rawFibreMarking, subst_familyAt, subst_length, subst_columnCount, subst_profile, subst_diagramRadix,
    subst_rowColours, subst_retainedFillingCount, subst_rowBuffer, subst_columnData, subst_derivedRow,
    subst_rowVanishes, subst_lt]
  exact marking_row_killed _ _ _ _ _ _ (increasingFillings _ _) _ _ (var 0) (var 2) (var 1) valid
    (increasing_rows_valid _ _ valid.andE₂.andE₁) hi (degree_le_common_left _ _ _ _ _ _ (var 0) hi)

/-- Under the validity predicate, the column-raising derivations of all colours and all columns
kill the buffer of every row of the coefficient table of the family. -/
theorem marked_table_killed (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] tableKilled
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) q (length (familyAt S q c)) := by
  unfold tableKilled tableKilledAt rowsKilled
  ipra_enter [hi] with [valid] using [subst_sourceInputsValid, subst_markedTable, subst_markedHorizon,
    subst_rawFibreMarking, subst_familyAt, subst_length, subst_columnCount, subst_profile, subst_diagramRadix,
    subst_rowColours, subst_rowBuffer, subst_columnData, subst_derivedRow, subst_rowVanishes, subst_lt]
  exact marking_row_killed _ _ _ _ _ _ (rawFibreMarking _ _ (familyAt _ _ _) _) _ _ (var 0) (var 2) (var 1) valid
    (raw_fibre_marking_valid _ _ _ _ (valid_fibre_coverage _ _ _ _ _ _ valid)) hi
    (degree_le_common_right _ _ _ _ _ _ (var 0) hi)

/-! ## The rows are in the class -/

private theorem raised_at_of_table (T H b Rc q R i a : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (killed : Γ ⊢[PRAAx] tableKilled T H b Rc q R) : Γ ⊢[PRAAx] raisedAt (rowBuffer T i H) H b Rc q a := by
  unfold raisedAt
  ipra_enter [hk] with [hi, killed] using [subst_tableKilled, subst_rowBuffer, subst_lt, subst_entry,
    ConciseIPRA.PTm.subst_succ]
  exact rows_killed_at colourBody labelBody shiftBody _ _ _ _ _ _ _
    (table_killed_at _ _ _ _ _ _ _ (var 0) killed) hi

/-- Condition (R) for the buffer of a row of a table whose rows are killed by the column-raising
derivations. -/
theorem raised_of_table (T H b Rc q R i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (killed : Γ ⊢[PRAAx] tableKilled T H b Rc q R) : Γ ⊢[PRAAx] raisedClass (rowBuffer T i H) H b Rc q := by
  unfold raisedClass
  ipra_enter [ha] with [hi, killed] using [subst_tableKilled, subst_rowBuffer, subst_lt]
  exact raised_at_of_table _ _ _ _ _ _ _ (var 0) hi killed

/-- Under the validity predicate, the buffer of every row of the coefficient table of the increasing
fillings is in the class. -/
theorem increasing_row_in_class (D U S r c q i : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (columnCount (profile S r c)))) :
    Γ ⊢[PRAAx] semiClass
      (rowBuffer (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) i
        (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
          (columnCount (profile S r c)) (length (familyAt S q c))))
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c)) :=
  (left_row_supported _ _ _ _ _ i hi).andI
    (raised_of_table _ _ _ _ _ _ i hi (increasing_table_killed D U S r c q valid))

/-- Under the validity predicate, the buffer of every row of the coefficient table of the family is
in the class. -/
theorem family_row_in_class (D U S r c q t : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c))) :
    Γ ⊢[PRAAx] semiClass
      (rowBuffer (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) t
        (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
          (columnCount (profile S r c)) (length (familyAt S q c))))
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c)) :=
  (right_row_supported _ _ _ _ _ t ht).andI
    (raised_of_table _ _ _ _ _ _ t ht (marked_table_killed D U S r c q valid))

/-! ## The reduction -/

/-- Uniqueness in the class of semi-invariant rows of the cell `(q, c)`: every coefficient buffer of
the horizon of the marked table that satisfies conditions (S) and (R) and is annihilated by the
triangular right inverse of the marked table on the pivot degrees is null. -/
def sourceUniqueness (D U S r c q : PTm n) : Fm PTm n :=
  uniqueness
    (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
    (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))
    (integerTable
      (markedInverse D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))
        (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))))
      (length (familyAt S q c)))

/-- Under the validity predicate, uniqueness in the class gives the per-row expansion statement:
every increasing-filling row is a combination of the rows of the family. -/
theorem expansion_rows_of_source_uniqueness (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) (unique : Γ ⊢[PRAAx] sourceUniqueness D U S r c q) :
    Γ ⊢[PRAAx] expansionRows
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c)))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))))
      (length (familyAt S q c)) :=
  expansion_rows_of_uniqueness _ _ _ _ _ _ (diagramRadix D (columnCount (profile S r c))) (rowColours S) q
    (marked_right_inverse D _ (columnCount (profile S r c)) (length (familyAt S q c))
      (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c)
      (pivot_triangular_of_identity _ (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))
        (length (familyAt S q c)) _ _ (raw_pivot_identity D U S r c q valid))).andE₂
    (increasing_table_killed D U S r c q valid) (marked_table_killed D U S r c q valid) unique

/-- Under the validity predicate of the source inputs, uniqueness in the class of semi-invariant
rows gives the original result of the marking search. Uniqueness is the only hypothesis besides
validity. -/
theorem search_result_of_uniqueness (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (unique : Γ ⊢[PRAAx] sourceUniqueness D U S r c q) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_row_expansions D U S r c q valid (expansion_rows_of_source_uniqueness D U S r c q valid unique)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiReduction
