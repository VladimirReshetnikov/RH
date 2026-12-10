import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotMember
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionMinorCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInverseCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInvariant

/-!
# The marked rows of a valid source diagram are the fillings of the family members

Let `D`, `U`, `S`, `r`, `c`, `q` satisfy the validity predicate
`SourceCoefficientReductionInvariant.sourceInputsValid`, let `d = columnCount (profile S r c)`,
`F = familyAt S q c` and `P = rawFibreMarking D U F d` the raw-order marking. Row `i` of
`diagramPolynomials D P d (length F)` is the filling that the marked coefficient table reads; the
term `memberFilling S c F[i]` is the filling built from the family member alone.

Statements, for arbitrary terms in an arbitrary context, under the validity predicate:

* `diagram_member_columns`: the two fillings have equal heights and label matrices with equal
  cells in every column (`columnsEqual`);
* `diagram_member_polynomial`, `diagram_member_horizon`: they have the same filling polynomial and
  the same horizon, at every radix;
* `marked_cell_member`: a cell of the marked coefficient table, at a degree up to the marked
  horizon, is the coefficient of that degree of the filling polynomial of the member at the
  diagram radix;
* `member_horizon_le_marked`, `supported_degree_le_marked`: the horizon of the polynomial of a
  member is at most the marked horizon, so a degree with a nonzero coefficient is at most the
  marked horizon;
* `diagram_degree_height_total`, `height_total_le_degree`, `diagram_radix_large`: the diagram
  degree is the height total of the cell, and the diagram radix `diagramDegree D d + 2` is a
  successor whose predecessor is at least the height total.

`cells_equal_of_paired` and `diagram_degree_prefix` are the generic parts: label matrices paired
with entrywise equal row lists have equal cells, and the degree of a diagram with the heights of a
profile is the height prefix sum of the profile.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotDiagram

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual entries_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon markedTable)
open SourceCoefficientReductionMinorCongruence
  (cellsEqual rowCellsEqual columnsEqual filling_polynomial_congr)
open SourceCoefficientReductionPivotMember
  (memberFilling member_height_at member_paired heightTotal height_total_prefix)
open SourceCoefficientReductionPivotPrefix (heightBody heightPrefix height_body_at)
open TerminalBorderingColumns (columnCount heightAt input_column_count input_height_at)
open TerminalBorderingSelectedLabel (pairedPrefix paired_prefix_at)
open TerminalDiagramRadix (diagramRadix diagramDegree marked_column_height)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows marked_source_paired_prefix)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingPolynomialRows (coefficient_table_at degree_le_common_right)
open TerminalFillingProductAction (fillingValid height retainedFillingCount)
open TerminalSourceColourCoverage (raw_fibre_coverage_of_complete)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_familyAt)
open TerminalSourceFamilyTable (tableSize profile familyAt columns)
open TerminalSourceRawBranchLayout (tableDiagramShape table_diagram_shape_at)
open TerminalSourceRawFibreCoverage
  (rawFibreCoverage raw_fibre_marking_valid raw_fibre_marked_entries_equal)
open TerminalSourceRawFibreMarking (rawFibreMarking)

open private originalHeightBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Label matrices paired with the same rows -/

/-- Two label matrices that pair entrywise equal row lists with the column ordinals have equal
cells. The three heights are equal terms; the equalities are hypotheses so that no formula has to
be transported. -/
theorem cells_equal_of_paired (E E' R R' m m' m'' : PTm n)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m') (paired' : Γ ⊢[PRAAx] pairedPrefix E' R' m'')
    (same : Γ ⊢[PRAAx] entriesEqual R R' m') (h' : Γ ⊢[PRAAx] m ≐ m') (h'' : Γ ⊢[PRAAx] m ≐ m'') :
    Γ ⊢[PRAAx] cellsEqual E E' m := by
  unfold cellsEqual rowCellsEqual
  ipra_enter [hr, hk] with [paired, paired', same, h', h'']
  have hr' := lt_congr (.eqRefl _) h' hr
  exact (paired_prefix_at _ _ _ (var 1) (var 0) paired hr' (lt_congr (.eqRefl _) h' hk)).eqTrans
    ((congrPairT (entries_at _ _ _ (var 1) same hr') (.eqRefl _)).eqTrans
      (paired_prefix_at _ _ _ (var 1) (var 0) paired'
        (lt_congr (.eqRefl _) h'' hr) (lt_congr (.eqRefl _) h'' hk)).eqSymm)

/-! ## The marked row and the member filling -/

/-- Row `i` of the selected-variable records of the raw-order marking of the family at `(q, c)`. -/
def markedRow (D U S r c q i : PTm n) : PTm n :=
  entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
    (columnCount (profile S r c)) (length (familyAt S q c))) i

/-- The filling of member `i` of the family at `(q, c)`. -/
def memberRow (S q c i : PTm n) : PTm n := memberFilling S c (entry (familyAt S q c) i)

ipra_subst markedRow [subst_familyAt]
ipra_subst memberRow [subst_familyAt]

/-- Column `j` of the marked row and of the member filling: equal heights and equal label cells.
The hypotheses are the conjuncts of the validity predicate that the proof uses, and the fibre
coverage that follows from them. -/
theorem diagram_member_column (D U S r c q i j : PTm n)
    (fv : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (cover : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S q c) (columnCount (profile S r c)))
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S q c)))
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c))) :
    Γ ⊢[PRAAx] (sndT (entry (markedRow D U S r c q i) j) ≐ sndT (entry (memberRow S q c i) j)) ⋏
      cellsEqual (fstT (entry (markedRow D U S r c q i) j)) (fstT (entry (memberRow S q c i) j))
        (sndT (entry (markedRow D U S r c q i) j)) :=
  let p := profile S r c
  let d := columnCount p
  let F := familyAt S q c
  let P := rawFibreMarking D U F d
  let h := height (entry D j)
  let hs := table_diagram_shape_at D U p j shape hj
  let sourceJ := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj
  let hA := marked_column_height D P d (length F) i j hi hj
  let hTable := hs.andE₂.eqTrans (input_height_at _ _ _ _ _ _)
  let hM := member_height_at S c (entry F i) j sourceJ
  (hA.eqTrans (hTable.eqTrans hM.eqSymm)).andI
    (cells_equal_of_paired _ _ _ _ _ h (tableRowHeight S c j)
      (marked_source_paired_prefix D P U d (length F) i j hi hj fv
        (raw_fibre_marking_valid D U F d cover) hs.andE₁)
      (member_paired S c (entry F i) j sourceJ)
      (raw_fibre_marked_entries_equal D U F d i j cover hi hj) hA (hA.eqTrans hTable))

/-- Under the validity predicate, every live raw row has an ordinal in the original fibre. -/
theorem valid_fibre_coverage (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S q c) (columnCount (profile S r c)) :=
  raw_fibre_coverage_of_complete D U S r c q valid.andE₂.andE₂.andE₁ valid.andE₂.andE₂.andE₂.andE₁
    valid.andE₁

/-- Under the validity predicate, row `i` of the selected-variable records of the raw-order marking
and the filling of the family member `i` have equal heights and label matrices with equal cells in
every column. -/
theorem diagram_member_columns (D U S r c q i : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S q c))) :
    Γ ⊢[PRAAx] columnsEqual
      (entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) i)
      (memberFilling S c (entry (familyAt S q c) i)) (columnCount (profile S r c)) := by
  change Γ ⊢[PRAAx] columnsEqual (markedRow D U S r c q i) (memberRow S q c i) (columnCount (profile S r c))
  unfold columnsEqual
  have fv := valid.andE₂.andE₁
  have shape := valid.andE₂.andE₂.andE₁
  have cover := valid_fibre_coverage D U S r c q valid
  ipra_enter [hj] with [fv, shape, cover, hi] using [subst_familyAt]
  exact diagram_member_column _ _ _ _ _ _ _ (var 0) fv shape cover hi hj

/-- Under the validity predicate, the marked row and the member filling have the same filling
polynomial, at every radix. -/
theorem diagram_member_polynomial (D U S r c q i b' : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) (hi : Γ ⊢[PRAAx] lt i (length (familyAt S q c))) :
    Γ ⊢[PRAAx] fillingPolynomial
        (entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
          (columnCount (profile S r c)) (length (familyAt S q c))) i) b' (columnCount (profile S r c)) ≐
      fillingPolynomial (memberFilling S c (entry (familyAt S q c) i)) b' (columnCount (profile S r c)) :=
  filling_polynomial_congr _ _ b' _ (diagram_member_columns D U S r c q i valid hi)

/-- Under the validity predicate, the marked row and the member filling have the same horizon, at
every radix. -/
theorem diagram_member_horizon (D U S r c q i b' : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) (hi : Γ ⊢[PRAAx] lt i (length (familyAt S q c))) :
    Γ ⊢[PRAAx] fillingHorizon
        (entry (diagramPolynomials D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
          (columnCount (profile S r c)) (length (familyAt S q c))) i) b' (columnCount (profile S r c)) ≐
      fillingHorizon (memberFilling S c (entry (familyAt S q c) i)) b' (columnCount (profile S r c)) :=
  congrPred (congrFst (diagram_member_polynomial D U S r c q i b' valid hi))

/-! ## The marked coefficient table -/

/-- Under the validity predicate, a cell of the marked coefficient table at a degree up to the
marked horizon is the coefficient of that degree of the filling polynomial of the family member,
at the diagram radix. -/
theorem marked_cell_member (D U S r c q t e : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c)))
    (he : Γ ⊢[PRAAx] le e (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))) :
    Γ ⊢[PRAAx] cell (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) t e ≐
      exponentCoefficient
        (fillingPolynomial (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
          (columnCount (profile S r c)))
        (fillingHorizon (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
          (columnCount (profile S r c))) e := by
  let d := columnCount (profile S r c)
  let F := familyAt S q c
  let P := rawFibreMarking D U F d
  let b := diagramRadix D d
  let A := entry (diagramPolynomials D P d (length F)) t
  have read : Γ ⊢[PRAAx] cell (markedTable D P d (length F)) t e ≐
      exponentCoefficient (fillingPolynomial A b d) (fillingHorizon A b d) e :=
    coefficient_table_at (diagramPolynomials D P d (length F)) b d (length F)
      (markedHorizon D P d (length F)) t e ht he
  refine read.eqTrans ?_
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
    with [diagram_member_polynomial D U S r c q t b valid ht, diagram_member_horizon D U S r c q t b valid ht,
      .eqRefl e]

/-- Under the validity predicate, the horizon of the filling polynomial of a family member, at the
diagram radix, is at most the marked horizon. -/
theorem member_horizon_le_marked (D U S r c q t : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c))) :
    Γ ⊢[PRAAx] le
      (fillingHorizon (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
        (columnCount (profile S r c)))
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))) :=
  let d := columnCount (profile S r c)
  let F := familyAt S q c
  let P := rawFibreMarking D U F d
  let b := diagramRadix D d
  le_congr (diagram_member_horizon D U S r c q t b valid ht) (.eqRefl _)
    (degree_le_common_right (increasingPolynomials D d) (diagramPolynomials D P d (length F)) b d
      (retainedFillingCount D d) (length F) t ht)

/-- Under the validity predicate, a degree at which the filling polynomial of a family member has
a nonzero coefficient, at the diagram radix, is at most the marked horizon. -/
theorem supported_degree_le_marked (D U S r c q t e : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c)))
    (support : Γ ⊢[PRAAx] neg (exponentCoefficient
      (fillingPolynomial (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
        (columnCount (profile S r c)))
      (fillingHorizon (memberFilling S c (entry (familyAt S q c) t)) (diagramRadix D (columnCount (profile S r c)))
        (columnCount (profile S r c))) e ≐ qzero)) :
    Γ ⊢[PRAAx] le e (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c))) :=
  .orE (lt_or_le _ e) (.botE _ (.impE support.wk (exponent_outside _ _ _ Prf.hyp0)))
    (le_trans Prf.hyp0 (member_horizon_le_marked D U S r c q t valid ht).wk)

/-! ## The diagram radix -/

/-- The degree of a diagram whose columns have the heights of a profile is the height prefix sum
of the profile at its column count. -/
theorem diagram_degree_prefix (D U p : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U p) :
    Γ ⊢[PRAAx] diagramDegree D (columnCount p) ≐ heightPrefix p (columnCount p) := by
  unfold diagramDegree heightPrefix
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [shape]
  rw [height_body_at]
  simpa [originalHeightBody, inst2] using (table_diagram_shape_at _ _ _ (var 0) shape hj).andE₂

/-- Under the validity predicate, the diagram degree is the height total of the cell. -/
theorem diagram_degree_height_total (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] diagramDegree D (columnCount (profile S r c)) ≐ heightTotal S c :=
  (diagram_degree_prefix D U (profile S r c) valid.andE₂.andE₂.andE₁).eqTrans (height_total_prefix S r c).eqSymm

/-- Under the validity predicate, the height total of the cell is at most the successor of the
diagram degree. The diagram radix is, by definition, the successor of that successor. -/
theorem height_total_le_degree (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] le (heightTotal S c) (succ (diagramDegree D (columnCount (profile S r c)))) :=
  le_congr (diagram_degree_height_total D U S r c q valid) (.eqRefl _) (le_succ_self _)

/-- The diagram radix is the successor of the successor of the diagram degree. -/
theorem diagram_radix_succ (D d : PTm n) : Γ ⊢[PRAAx] diagramRadix D d ≐ succ (succ (diagramDegree D d)) :=
  .eqRefl _

/-- Under the validity predicate, the diagram radix is the successor of its predecessor, and the
predecessor is at least the height total of the cell. -/
theorem diagram_radix_large (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] (diagramRadix D (columnCount (profile S r c)) ≐
        succ (pred (diagramRadix D (columnCount (profile S r c))))) ⋏
      le (heightTotal S c) (pred (diagramRadix D (columnCount (profile S r c)))) :=
  (congrSucc (pred_succ _)).eqSymm.andI
    (le_congr (.eqRefl _) (pred_succ _).eqSymm (height_total_le_degree D U S r c q valid))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotDiagram
