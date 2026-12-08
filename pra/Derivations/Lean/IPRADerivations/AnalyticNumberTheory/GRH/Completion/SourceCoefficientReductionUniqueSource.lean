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
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Signum (sg sg_zero)
open SourceCoefficientReductionCertificate (increasingTable subst_increasingTable)
open SourceCoefficientReductionExpansionRows (expansionRows)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon subst_markedHorizon markedTable subst_markedTable)
open SourceCoefficientReductionPivotDiagram (valid_fibre_coverage)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid subst_pivotColumns)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionSemiClass
  (nonzeroBody nonzero_body_at rowCount supportCount supportWithin subst_supportWithin support_within_at
    subst_semiClass subst_rowNull)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured diagram_row_heights increasing_rows_valid)
open SourceCoefficientReductionSemiPivotNull (subst_pivotNull)
open SourceCoefficientReductionSemiPivotReduction (sourcePivotUniqueness expansion_rows_of_pivot_uniqueness)
open SourceCoefficientReductionUniqueClass
open SourceCoefficientReductionUniqueColumnSums (tableWeight subst_tableWeight weightTerm weight_body_at table_height_le)
open SourceCoefficientReductionUniqueMember (lowDegree subst_lowDegree)
open SourceCoefficientReductionUniqueMonomial (heightsWithin filling_monomial)
open SourceCoefficientReductionUniqueWeightClass
  (cellTerm cellBody cell_body_at cellWeight subst_cellWeight weightAt subst_weightAt subst_weightClass
    source_class_weight_at)
open SourceCoefficientReductionUniqueWeightReduction
  (sourceWeightedUniqueness weightedPivotUniqueness pivot_uniqueness_of_weighted search_result_of_weighted_uniqueness)
open TerminalBorderingColumns (columnCount subst_columnCount input_column_count input_height_at)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagramDegree subst_diagramDegree marked_column_height)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials increasingFillings)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)
open TerminalFillingProductAction (height retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyRowBounds (subst_familyAt tableRowHeight)
open TerminalSourceFamilyTable
  (profile subst_profile familyAt rowColours subst_rowColours columnColours subst_columnColours columns
    subst_columns horizon subst_horizon)
open TerminalSourceRawBranchLayout (tableDiagramShape subst_tableDiagramShape table_diagram_shape_at)
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)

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
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [shape] using [subst_tableDiagramShape, subst_profile, subst_columns, subst_columnColours,
    SourceCoefficientReductionUniqueWeight.subst_weightData, SourceCoefficientReductionUniqueColumnSums.subst_weightData]
  exact (cell_body_at _ _ _ _ (var 0)).eqTrans
    ((congrMul (.eqRefl _) (Common.congrSg (congrMonus (diagram_height _ _ _ _ _ (var 0) shape hj) (.eqRefl _)))).eqTrans
      (weight_body_at _ _ _ _ (var 0)).eqSymm)

private theorem sign_pair_le (h k : PTm n) : Γ ⊢[PRAAx] le (sg (monus h k) + sg (monus h (succ k))) h := by
  refine .orE (lt_or_le k h) ?_ ?_
  · have first : lt k h :: Γ ⊢[PRAAx] le (succ k) h := Prf.hyp0
    refine .orE (lt_or_eq_of_le first) ?_ ?_
    · have second : lt (succ k) h :: lt k h :: Γ ⊢[PRAAx] le (succ (succ k)) h := Prf.hyp0
      exact le_trans (Common.add_le_add (Common.sg_le_one _) (Common.sg_le_one _))
        (le_trans (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left two (zero_le k))) second)
    · have none : (succ k ≐ h) :: lt k h :: Γ ⊢[PRAAx] sg (monus h (succ k)) ≐ zero :=
        (Common.congrSg (monus_eq_zero_of_eq Prf.hyp0)).eqTrans sg_zero
      exact le_congr ((congrAdd (.eqRefl _) none).eqTrans (add_zero _)).eqSymm (.eqRefl _)
        (le_trans (Common.sg_le_one _) (le_trans (Common.one_le_succ k) first.wk))
  · have low : le h k :: Γ ⊢[PRAAx] le h k := Prf.hyp0
    exact le_congr ((congrAdd ((Common.congrSg low).eqTrans sg_zero)
      ((Common.congrSg (le_trans low (le_succ_self k))).eqTrans sg_zero)).eqTrans (add_zero zero)).eqSymm (.eqRefl _)
      (zero_le h)

private theorem cell_pair_le (D κs τ k j : PTm n) :
    Γ ⊢[PRAAx] le (cellTerm D κs τ k j + cellTerm D κs τ (succ k) j) (height (entry D j)) := by
  unfold cellTerm
  exact le_congr (mul_add _ _ _) (one_mul _)
    (Common.mul_le_mul (Common.eqb_le_one (entry κs j) τ) (sign_pair_le (height (entry D j)) k))

private theorem degree_succ (D J : PTm n) :
    Γ ⊢[PRAAx] diagramDegree D (succ J) ≐ diagramDegree D J + height (entry D J) := by
  have step := sum_succ' (Γ := Γ) originalHeightBody J D
  have read : inst2 originalHeightBody J D = height (entry D J) := by
    simp only [originalHeightBody, inst2, TerminalFillingProductAction.subst_height, subst_entry, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rwa [read] at step

private theorem pair_next (D κs τ k J : PTm n)
    (ih : Γ ⊢[PRAAx] le (cellWeight D κs τ k J + cellWeight D κs τ (succ k) J) (diagramDegree D J)) :
    Γ ⊢[PRAAx] le (cellWeight D κs τ k (succ J) + cellWeight D κs τ (succ k) (succ J)) (diagramDegree D (succ J)) := by
  have s (i : PTm n) : Γ ⊢[PRAAx] cellWeight D κs τ i (succ J) ≐ cellWeight D κs τ i J + cellTerm D κs τ i J :=
    (sum_succ' cellBody J _).eqTrans (congrAdd (.eqRefl _) (cell_body_at D κs τ i J))
  exact le_congr (Prf.eqTrans (by ipra_ring) (congrAdd (s k) (s (succ k))).eqSymm) (degree_succ D J).eqSymm
    (Common.add_le_add ih (cell_pair_le D κs τ k J))

/-- The weights of one colour at `k` and at `k + 1` add up to at most the total height of the diagram. -/
theorem weight_pair_le (D κs τ k J : PTm n) :
    Γ ⊢[PRAAx] le (cellWeight D κs τ k J + cellWeight D κs τ (succ k) J) (diagramDegree D J) := by
  ipra_qfind_at J with (le (cellWeight (Syn.shift D) (Syn.shift κs) (Syn.shift τ) (Syn.shift k) (var 0) +
      cellWeight (Syn.shift D) (Syn.shift κs) (Syn.shift τ) (succ (Syn.shift k)) (var 0))
      (diagramDegree (Syn.shift D) (var 0))) (le_QF _ _)
    [subst_le, PTm.subst_add, subst_cellWeight, subst_diagramDegree]
  · exact le_congr ((congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans (add_zero zero)).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih]
    exact pair_next _ _ _ _ (var 0) ih

/-- The diagram radix is above the sum of two weights of one colour at `k` and `k + 1` plus one. -/
theorem diagram_room (D U S r c : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c)) :
    Γ ⊢[PRAAx] roomLaw (diagramRadix D (columnCount (profile S r c))) S c := by
  unfold roomLaw
  ipra_enter with [shape] using [subst_tableDiagramShape, subst_profile, subst_diagramRadix, subst_columnCount]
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

ipra_subst rowMonomial [subst_up_shift', subst_lt, subst_neg, subst_recode, subst_cell, subst_qzero, subst_lowDegree,
  ConciseIPRA.PTm.subst_succ]
ipra_subst tableMonomial [subst_up_shift', subst_lt, subst_rowMonomial]

theorem table_monomial_at (A R H b L q i e : PTm n) (h : Γ ⊢[PRAAx] tableMonomial A R H b L q)
    (hi : Γ ⊢[PRAAx] lt i R) (he : Γ ⊢[PRAAx] lt e (succ H)) (hx : Γ ⊢[PRAAx] neg (recode (cell A i e) ≐ qzero)) :
    Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  have row : Γ ⊢[PRAAx] rowMonomial A H b L q i := by
    ipra_elim h at i with [hi] using [tableMonomial, subst_rowMonomial]
  ipra_elim row at e with [he, hx] using [rowMonomial, subst_neg, subst_recode, subst_cell, subst_qzero,
    subst_lowDegree, ConciseIPRA.PTm.subst_succ]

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
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [h, he, hne] using [subst_tableMonomial, subst_lt, subst_neg, subst_lowDegree, subst_pairT,
    ConciseIPRA.PTm.subst_succ]
  exact count_term_zero _ _ _ _ _ _ _ (var 0) h he hne hi

private theorem monomial_of_support_at (X H M B R N b L q e : PTm n) (support : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (left : Γ ⊢[PRAAx] tableMonomial M R H b L q) (right : Γ ⊢[PRAAx] tableMonomial B N H b L q)
    (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) : Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  have he := live_inside X H e hx
  refine .orE (eq_or_ne (lowDegree b L q e) e) Prf.hyp0 ?_
  have hne : neg (lowDegree b L q e ≐ e) :: Γ ⊢[PRAAx] neg (lowDegree b L q e ≐ e) := Prf.hyp0
  have none : neg (lowDegree b L q e ≐ e) :: Γ ⊢[PRAAx] supportCount M B R N e ≐ zero :=
    (congrAdd (count_zero M R H b L q e left.wk he.wk hne) (count_zero B N H b L q e right.wk he.wk hne)).eqTrans
      (add_zero zero)
  exact .botE _ (.impE (support_within_at X H M B R N e support.wk he.wk hx.wk) none)

/-- If the live degrees of the rows of two tables are monomials in the rows below `q`, so are the live degrees of a buffer
whose support lies in the union of their supports. -/
theorem monomial_of_support (X H M B R N b L q : PTm n) (support : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (left : Γ ⊢[PRAAx] tableMonomial M R H b L q) (right : Γ ⊢[PRAAx] tableMonomial B N H b L q) :
    Γ ⊢[PRAAx] monomialLaw X H b L q := by
  unfold monomialLaw
  ipra_enter [hx] with [support, left, right] using [subst_supportWithin, subst_tableMonomial, subst_neg, subst_recode,
    subst_exponentCoefficient, subst_qzero]
  exact monomial_of_support_at _ _ _ _ _ _ _ _ _ (var 0) support left right hx

private theorem marking_heights (D U S r c P C i : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] heightsWithin (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
      (columnCount (profile S r c)) (horizon S) := by
  unfold heightsWithin
  ipra_enter [hj] with [shape, hi] using [subst_tableDiagramShape, subst_profile, subst_columnCount,
    subst_diagramPolynomials, subst_entry, subst_horizon, subst_lt]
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
  have read : Γ ⊢[PRAAx] cell (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
      (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H) i e ≐
      exponentCoefficient
        (fillingPolynomial (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
        (fillingHorizon (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
          (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))) e :=
    coefficient_table_at _ _ _ C H i e hi (Order.le_of_lt_succ he)
  have support : Γ ⊢[PRAAx] neg (exponentCoefficient
      (fillingPolynomial (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)))
      (fillingHorizon (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c))) e ≐ qzero) :=
    .impI (.impE hx.wk ((recode_congr (read.wk.eqTrans Prf.hyp0)).eqTrans (recode_eq qzero qzero_canonical)))
  exact filling_monomial (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
    (TerminalFillingMarkedPairedRows.markedSourceRows D P U (columnCount (profile S r c)) i) (rowColours S)
    (columnColours S) q (columnCount (profile S r c)) (succ (diagramDegree D (columnCount (profile S r c))))
    (horizon S) (columnCount (profile S r c)) e
    (diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ valid.andE₂.andE₂.andE₁ valid.andE₂.andE₂.andE₂.andE₂
      marking hi)
    (diagram_row_heights D P (columnCount (profile S r c)) C i hi)
    (marking_heights D U S r c P C i valid.andE₂.andE₂.andE₁ hi) (le_refl _) support

private theorem marking_row_monomial (D U S r c q P C H i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] rowMonomial
      (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H)
      H (diagramRadix D (columnCount (profile S r c))) (horizon S) q i := by
  unfold rowMonomial
  ipra_enter [he, hx] with [valid, marking, hi] using [subst_sourceInputsValid, subst_markedRowsValid, subst_lt,
    subst_neg, subst_recode, subst_cell, subst_qzero, subst_coefficientTable, subst_diagramPolynomials,
    subst_diagramRadix, subst_columnCount, subst_profile, subst_horizon, subst_lowDegree, ConciseIPRA.PTm.subst_succ]
  exact marking_cell_monomial _ _ _ _ _ _ _ _ _ _ (var 0) valid marking hi he hx

/-- Under the validity predicate, for a list `P` of `C` row selections that lie in the diagram: the live degrees of the
coefficient table of the list at the diagram radix are monomials in the rows below `q`. -/
theorem marking_table_monomial (D U S r c q P C H : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) :
    Γ ⊢[PRAAx] tableMonomial
      (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H)
      C H (diagramRadix D (columnCount (profile S r c))) (horizon S) q := by
  unfold tableMonomial
  ipra_enter [hi] with [valid, marking] using [subst_sourceInputsValid, subst_markedRowsValid, subst_lt,
    subst_rowMonomial, subst_coefficientTable, subst_diagramPolynomials, subst_diagramRadix, subst_columnCount,
    subst_profile, subst_horizon]
  exact marking_row_monomial _ _ _ _ _ _ _ _ _ (var 0) valid marking hi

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

ipra_subst sourceSupport [subst_supportWithin, subst_markedHorizon, subst_increasingTable, subst_markedTable,
  subst_rawFibreMarking, subst_familyAt, subst_length, subst_columnCount, subst_profile, subst_retainedFillingCount]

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

private theorem weight_at_congr (H b Rc τ k : PTm n) {w w' : PTm n} (h : Γ ⊢[PRAAx] w ≐ w')
    (hw : Γ ⊢[PRAAx] weightAt X H b Rc τ k q w) : Γ ⊢[PRAAx] weightAt X H b Rc τ k q w' := by
  ipra_eqSubsts (weightAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : Fm PTm 8)
    with [.eqRefl X, .eqRefl H, .eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k, .eqRefl q, h] from hw
    using [subst_weightAt]

private theorem source_cell_at (τ k : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] sourceSupport D U S r c q X) :
    Γ ⊢[PRAAx] weightAt X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q (tableWeight S c τ k) :=
  weight_at_congr q X _ _ _ τ k (cell_weight_table D U S r c τ k valid.andE₂.andE₂.andE₁)
    (source_class_weight_at D U S r c q X τ k valid support)

theorem source_cells (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] sourceSupport D U S r c q X) :
    Γ ⊢[PRAAx] cellLaw X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) S c q := by
  refine .allI (.allI ?_)
  have valid' := valid.shift.shift
  have support' := support.shift.shift
  simp only [Fm.shift, Syn.shift, subst_sourceInputsValid, subst_sourceSupport, subst_markedHorizon,
    subst_rawFibreMarking, subst_familyAt, subst_length, subst_columnCount, subst_profile, subst_diagramRadix,
    subst_rowColours, Syn.subst_var] at valid' support' ⊢
  exact source_cell_at _ _ _ _ _ _ _ _ (var 0) valid' support'

end Source

/-! ## The theorems -/

/-- Under the validity predicate of the source inputs, a row of the class of the cell `(q, c)` that vanishes at the pivot
degrees of the computed family is zero. -/
theorem source_weighted_uniqueness (D U S r c q : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q) :
    Γ ⊢[PRAAx] sourceWeightedUniqueness D U S r c q := by
  unfold sourceWeightedUniqueness weightedPivotUniqueness
  ipra_enter [member, weight, null] with [valid] using [subst_sourceInputsValid, subst_semiClass, subst_weightClass,
    subst_pivotNull, subst_rowNull, subst_markedHorizon, subst_rawFibreMarking, subst_familyAt, subst_columnCount,
    subst_profile, subst_length, subst_diagramRadix, subst_rowColours, subst_columnColours, subst_increasingTable,
    subst_markedTable, subst_retainedFillingCount, subst_pivotColumns]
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
