import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueClass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueWeightReduction

/-!
# The marking search succeeds on every valid source input

Notation as in `SourceCoefficientReductionUniqueWeightReduction`. The only hypothesis of the theorems of this module is
the bounded validity predicate `sourceInputsValid D U S r c q` of the inputs: a diagram code `D`, the table `U` of its colour
fibres, a packed shape `S`, a profile row `r`, a height ordinal `c` and a row count `q`.

* `source_weighted_uniqueness`: `sourceWeightedUniqueness D U S r c q` holds. A row of the class of the cell `(q, c)` that
  vanishes at the pivot degrees of the family is zero.
* `source_pivot_uniqueness`, `source_expansion_rows`: the consequences for
  `SourceCoefficientReductionSemiPivotReduction.sourcePivotUniqueness` and for the expansion statement `expansionRows` (every
  increasing-filling row is a combination of the rows of the computed family).
* `source_search_result`: the original result of the marking search, `searchResult D d` with
  `d = columnCount (profile S r c)`.
* `source_search_result_closed`: the same statement as one closed derivation with the six inputs universally quantified
  in the object language.

The proof checks that a row with condition (S) is in the intrinsic class of `SourceCoefficientReductionUniqueClass` at the
diagram radix, whose value is the total height of the diagram plus two:

* the weight of the cell read from the diagram is the weight read from the table (`cell_weight_table`), and two weights of
  one colour at `k` and `k + 1` add up to at most the total height (`weight_pair_le`);
* every live degree is a live degree of a row of one of the two tables, hence a monomial in the rows below `q`
  (`SourceCoefficientReductionUniqueMonomial.filling_monomial`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueSource

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Signum (sg sg_zero)
open SourceCoefficientReductionCertificate (increasingTable)
open SourceCoefficientReductionExpansionRows (expansionRows)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon markedTable)
open SourceCoefficientReductionPivotDiagram (valid_fibre_coverage)
open SourceCoefficientReductionPivotIdentity (pivotColumns)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionSemiClass (nonzeroBody nonzero_body_at rowCount supportWithin support_within_at)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured diagram_row_heights increasing_rows_valid)
open SourceCoefficientReductionSemiPivotNull (pivotNull)
open SourceCoefficientReductionSemiPivotReduction (sourcePivotUniqueness expansion_rows_of_pivot_uniqueness)
open SourceCoefficientReductionUniqueClass
open SourceCoefficientReductionUniqueColumnSums (tableWeight weight_body_at table_height_le)
open SourceCoefficientReductionUniqueMember (lowDegree)
open SourceCoefficientReductionUniqueMonomial (heightsWithin filling_monomial)
open SourceCoefficientReductionUniqueWeightClass
  (cellTerm cellBody cell_body_at cellWeight weightAt source_class_weight_at)
open SourceCoefficientReductionUniqueWeightReduction
  (sourceWeightedUniqueness weightedPivotUniqueness pivot_uniqueness_of_weighted search_result_of_weighted_uniqueness)
open TerminalBorderingColumns (columnCount input_column_count input_height_at)
open TerminalDiagramRadix (diagramRadix diagramDegree marked_column_height)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials increasingFillings)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)
open TerminalFillingProductAction (height retainedFillingCount)
open TerminalSourceFamilyRowBounds (subst_familyAt tableRowHeight)
open TerminalSourceFamilyTable (profile familyAt rowColours columnColours columns horizon)
open TerminalSourceRawBranchLayout (tableDiagramShape table_diagram_shape_at)
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking)

open private originalHeightBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The weight of the cell, read from the diagram and from the table -/

private theorem diagram_height (D U S r c j : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) : Γ ⊢[PRAAx] height (entry D j) ≐ tableRowHeight S c j :=
  (table_diagram_shape_at D U (profile S r c) j shape
    (lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj)).andE₂.eqTrans (input_height_at _ _ _ _ _ _)

/-- The weight of the cell read from the diagram is the weight read from the family table. -/
theorem cell_weight_table (D U S r c τ k : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c)) :
    Γ ⊢[PRAAx] cellWeight D (columnColours S) τ k (columnCount (profile S r c)) ≐ tableWeight S c τ k := by
  refine (congrAp2 (sumF cellBody) (input_column_count _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  unfold tableWeight
  ipra_sum_congr [hj] with [shape]
  exact (cell_body_at _ _ _ _ (var 0)).eqTrans
    ((congrMul (.eqRefl _) (Common.congrSg (congrMonus (diagram_height _ _ _ _ _ (var 0) shape hj) (.eqRefl _)))).eqTrans
      (weight_body_at _ _ _ _ (var 0)).eqSymm)

private theorem sign_pair_le (h k : PTm n) : Γ ⊢[PRAAx] le (sg (monus h k) + sg (monus h (succ k))) h := by
  have s1 := Common.sg_le_one (Γ := Γ) (monus h k)
  have s2 := Common.sg_le_one (Γ := Γ) (monus h (succ k))
  ipra_cases lt_or_le k h as [first, low] with [s1, s2]
  · ipra_cases lt_or_eq_of_le first as [second, eq] with [first, s1, s2]
    · ipra_le! with [s1, s2, second]
    · have none := (Common.congrSg (monus_eq_zero_of_eq eq)).eqTrans sg_zero
      ipra_le! with [none, s1, first]
  · have z1 := (Common.congrSg low).eqTrans sg_zero
    have z2 := (Common.congrSg (le_trans low (le_succ_self k))).eqTrans sg_zero
    ipra_le! with [z1, z2]

private theorem cell_pair_le (D κs τ k j : PTm n) :
    Γ ⊢[PRAAx] le (cellTerm D κs τ k j + cellTerm D κs τ (succ k) j) (height (entry D j)) :=
  le_congr (mul_add _ _ _) (one_mul _)
    (Common.mul_le_mul (Common.eqb_le_one (entry κs j) τ) (sign_pair_le (height (entry D j)) k))

private theorem pair_next (D κs τ k J : PTm n)
    (ih : Γ ⊢[PRAAx] le (cellWeight D κs τ k J + cellWeight D κs τ (succ k) J) (diagramDegree D J)) :
    Γ ⊢[PRAAx] le (cellWeight D κs τ k (succ J) + cellWeight D κs τ (succ k) (succ J)) (diagramDegree D (succ J)) := by
  have s (i : PTm n) : Γ ⊢[PRAAx] cellWeight D κs τ i (succ J) ≐ cellWeight D κs τ i J + cellTerm D κs τ i J :=
    (sum_succ' cellBody J _).eqTrans (congrAdd (.eqRefl _) (cell_body_at D κs τ i J))
  have degreeSucc : Γ ⊢[PRAAx] diagramDegree D (succ J) ≐ diagramDegree D J + height (entry D J) := by
    simpa [diagramDegree, originalHeightBody, inst2] using sum_succ' (Γ := Γ) originalHeightBody J D
  exact le_congr (Prf.eqTrans (by ipra_ring) (congrAdd (s k) (s (succ k))).eqSymm) degreeSucc.eqSymm
    (Common.add_le_add ih (cell_pair_le D κs τ k J))

/-- The weights of one colour at `k` and at `k + 1` add up to at most the total height of the diagram. -/
theorem weight_pair_le (D κs τ k J : PTm n) :
    Γ ⊢[PRAAx] le (cellWeight D κs τ k J + cellWeight D κs τ (succ k) J) (diagramDegree D J) := by
  ipra_induct J
  · exact le_congr ((congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans (add_zero zero)).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih]
    exact pair_next _ _ _ _ (var 0) ih

/-- The diagram radix is above the sum of two weights of one colour at `k` and `k + 1` plus one. -/
theorem diagram_room (D U S r c : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c)) :
    Γ ⊢[PRAAx] roomLaw (diagramRadix D (columnCount (profile S r c))) S c := by
  unfold roomLaw
  ipra_enter with [shape]
  exact Common.succ_le_succ (Common.succ_le_succ (le_congr
    (congrAdd (cell_weight_table _ _ _ _ _ _ _ shape) (cell_weight_table _ _ _ _ _ _ _ shape)) (.eqRefl _)
    (weight_pair_le _ _ _ _ _)))

/-! ## Every live degree is a monomial in the rows below `q` -/

/-- Every nonzero cell `(i, e)`, `e ≤ H`, of the row `i` of the table `A` is at a degree that is its part in the rows below
`q`. -/
def rowMonomial (A H b L q i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    neg (recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ qzero) ⟶
    lowDegree (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) ≐ var 0)

/-- Every one of the first `R` rows of the table `A` satisfies `rowMonomial`. -/
def tableMonomial (A R H b L q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶
    rowMonomial (Syn.shift A) (Syn.shift H) (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0))

ipra_subst rowMonomial [subst_up_shift']
ipra_subst tableMonomial [subst_up_shift']

theorem table_monomial_at (A R H b L q i e : PTm n) (h : Γ ⊢[PRAAx] tableMonomial A R H b L q)
    (hi : Γ ⊢[PRAAx] lt i R) (he : Γ ⊢[PRAAx] lt e (succ H)) (hx : Γ ⊢[PRAAx] neg (recode (cell A i e) ≐ qzero)) :
    Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  have row : Γ ⊢[PRAAx] rowMonomial A H b L q i := by
    ipra_elim h at i with [hi] using [tableMonomial]
  ipra_elim row at e with [he, hx] using [rowMonomial]

private theorem count_term_zero (A R H b L q e i : PTm n) (h : Γ ⊢[PRAAx] tableMonomial A R H b L q)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (hne : Γ ⊢[PRAAx] neg (lowDegree b L q e ≐ e)) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] inst2 nonzeroBody i (pairT A e) ≐ zero := by
  have null : Γ ⊢[PRAAx] recode (cell A i e) ≐ qzero :=
    .orE (eq_or_ne (recode (cell A i e)) qzero) Prf.hyp0
      (.botE _ (.impE hne.wk (table_monomial_at A R H b L q i e h.wk hi.wk he.wk Prf.hyp0)))
  exact (nonzero_body_at A e i).eqTrans ((congrMonus (.eqRefl one) (eqb_of_eq null)).eqTrans (monus_self one))

private theorem count_zero (A R H b L q e : PTm n) (h : Γ ⊢[PRAAx] tableMonomial A R H b L q)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (hne : Γ ⊢[PRAAx] neg (lowDegree b L q e ≐ e)) :
    Γ ⊢[PRAAx] rowCount A R e ≐ zero := by
  ipra_sum_zero [hi] with [h, he, hne]
  exact count_term_zero _ _ _ _ _ _ _ (var 0) h he hne hi

private theorem monomial_of_support_at (X H M B R N b L q e : PTm n) (support : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (left : Γ ⊢[PRAAx] tableMonomial M R H b L q) (right : Γ ⊢[PRAAx] tableMonomial B N H b L q)
    (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) : Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  have he := live_inside X H e hx
  ipra_cases eq_or_ne (lowDegree b L q e) e as [eq, hne] with [support, left, right, hx, he]
  · exact eq
  · have none := (congrAdd (count_zero M R H b L q e left he hne) (count_zero B N H b L q e right he hne)).eqTrans
      (add_zero zero)
    exact .botE _ (.impE (support_within_at X H M B R N e support he hx) none)

/-- If the live degrees of the rows of two tables are monomials in the rows below `q`, so are the live degrees of a buffer
whose support lies in the union of their supports. -/
theorem monomial_of_support (X H M B R N b L q : PTm n) (support : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (left : Γ ⊢[PRAAx] tableMonomial M R H b L q) (right : Γ ⊢[PRAAx] tableMonomial B N H b L q) :
    Γ ⊢[PRAAx] monomialLaw X H b L q := by
  unfold monomialLaw
  ipra_enter [hx] with [support, left, right]
  exact monomial_of_support_at _ _ _ _ _ _ _ _ _ (var 0) support left right hx

private theorem marking_heights (D U S r c P C i : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] heightsWithin (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
      (columnCount (profile S r c)) (horizon S) := by
  unfold heightsWithin
  ipra_enter [hj] with [shape, hi]
  have hj' := lt_congr (.eqRefl (var 0)) (input_column_count _ _ _ _ _) hj
  exact le_congr ((marked_column_height _ _ _ _ _ (var 0) hi hj).eqTrans (diagram_height _ _ _ _ _ (var 0) shape hj')).eqSymm
    (.eqRefl _) (table_height_le _ _ (var 0) hj')

private theorem marking_cell_monomial (D U S r c q P C H i e : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C)
    (he : Γ ⊢[PRAAx] lt e (succ H))
    (hx : Γ ⊢[PRAAx] neg (recode (cell (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
      (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H) i e) ≐ qzero)) :
    Γ ⊢[PRAAx] lowDegree (diagramRadix D (columnCount (profile S r c))) (horizon S) q e ≐ e := by
  let d := columnCount (profile S r c)
  let b := diagramRadix D d
  let F := entry (diagramPolynomials D P d C) i
  have read := coefficient_table_at (diagramPolynomials D P d C) b d C H i e hi (Order.le_of_lt_succ he)
  have support : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e ≐ qzero) :=
    .impI (.impE hx.wk ((recode_congr (read.wk.eqTrans Prf.hyp0)).eqTrans (recode_eq qzero qzero_canonical)))
  exact filling_monomial F (TerminalFillingMarkedPairedRows.markedSourceRows D P U d i) (rowColours S)
    (columnColours S) q d (succ (diagramDegree D d)) (horizon S) d e
    (diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ valid.andE₂.andE₂.andE₁ valid.andE₂.andE₂.andE₂.andE₂
      marking hi)
    (diagram_row_heights D P d C i hi) (marking_heights D U S r c P C i valid.andE₂.andE₂.andE₁ hi) (le_refl _)
    support

/-- Under the validity predicate, for a list `P` of `C` row selections that lie in the diagram: the live degrees of the
coefficient table of the list at the diagram radix are monomials in the rows below `q`. -/
theorem marking_table_monomial (D U S r c q P C H : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) :
    Γ ⊢[PRAAx] tableMonomial
      (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H)
      C H (diagramRadix D (columnCount (profile S r c))) (horizon S) q := by
  unfold tableMonomial rowMonomial
  ipra_enter [hi, he, hx] with [valid, marking]
  exact marking_cell_monomial _ _ _ _ _ _ _ _ _ (var 1) (var 0) valid marking hi he hx

/-! ## The rows with condition (S) are in the intrinsic class -/

section Source

variable (D U S r c q X : PTm n)

/-- Condition (S) of the cell `(q, c)` for the buffer `X`. -/
def sourceSupport : Fm PTm n :=
  supportWithin X
    (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (columnCount (profile S r c)) (length (familyAt S q c)))
    (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))

ipra_subst sourceSupport [subst_familyAt]

theorem source_monomial (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] sourceSupport D U S r c q X) :
    Γ ⊢[PRAAx] monomialLaw X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (horizon S) q :=
  monomial_of_support X _ _ _ _ _ _ _ _ support
    (marking_table_monomial D U S r c q (increasingFillings D (columnCount (profile S r c)))
      (retainedFillingCount D (columnCount (profile S r c))) _ valid
      (increasing_rows_valid D (columnCount (profile S r c)) valid.andE₂.andE₁))
    (marking_table_monomial D U S r c q (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (length (familyAt S q c)) _ valid
      (raw_fibre_marking_valid D U (familyAt S q c) (columnCount (profile S r c))
        (valid_fibre_coverage D U S r c q valid)))

theorem source_cells (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] sourceSupport D U S r c q X) :
    Γ ⊢[PRAAx] cellLaw X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) S c q := by
  refine .allI (.allI ?_)
  have valid' := valid.shift.shift
  have support' := support.shift.shift
  simp [Fm.shift, Syn.shift, subst_familyAt] at valid' support' ⊢
  have hw := source_class_weight_at _ _ _ _ _ _ _ (var 1) (var 0) valid' support'
  have hwt := cell_weight_table _ _ _ _ _ (var 1) (var 0) valid'.andE₂.andE₂.andE₁
  ipra_eqSubsts (weightAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : Fm PTm 8)
    with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, hwt] from hw

end Source

/-! ## The theorems -/

/-- Under the validity predicate of the source inputs, a row of the class of the cell `(q, c)` that vanishes at the pivot
degrees of the computed family is zero. -/
theorem source_weighted_uniqueness (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] sourceWeightedUniqueness D U S r c q := by
  unfold sourceWeightedUniqueness weightedPivotUniqueness
  ipra_enter [member, weight, null] with [valid] using [subst_familyAt]
  exact class_uniqueness (var 0) _ _ _ _ _
    (Common.succ_le_succ (Common.one_le_succ _)) valid.andE₁ (source_cells _ _ _ _ _ _ (var 0) valid member.andE₁)
    (diagram_room _ _ _ _ _ valid.andE₂.andE₂.andE₁) member.andE₂ (source_monomial _ _ _ _ _ _ (var 0) valid member.andE₁)
    null

/-- Under the validity predicate, uniqueness on the pivot degrees in the class of semi-invariant rows. -/
theorem source_pivot_uniqueness (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] sourcePivotUniqueness D U S r c q :=
  pivot_uniqueness_of_weighted D U S r c q valid (source_weighted_uniqueness D U S r c q valid)

/-- Under the validity predicate, every increasing-filling row of the diagram is a combination of the rows of the computed
family. -/
theorem source_expansion_rows (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] expansionRows
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c)))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))))
      (length (familyAt S q c)) :=
  expansion_rows_of_pivot_uniqueness D U S r c q valid (source_pivot_uniqueness D U S r c q valid)

/-- Under the validity predicate of the source inputs, the original marking search returns a marking that passes the
integral certificate. The validity predicate is the only hypothesis. -/
theorem source_search_result (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_weighted_uniqueness D U S r c q valid (source_weighted_uniqueness D U S r c q valid)

/-- The search result closed over its inputs: one derivation with the diagram, the fibre table, the packed shape, the
profile row, the height ordinal and the row count universally quantified in the object language. -/
theorem source_search_result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (sourceInputsValid (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ⟶
      searchResult (var 0) (columnCount (profile (var 2) (var 3) (var 4)))) :=
  closeUniv 6 (.impI (source_search_result _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueSource
