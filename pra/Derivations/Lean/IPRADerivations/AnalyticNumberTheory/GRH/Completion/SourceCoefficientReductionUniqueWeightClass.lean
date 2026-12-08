import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiReduction

/-!
# The weight condition for the rows of the class of semi-invariant rows

For a diagram `D` with column colours `κs`,

    cellWeight D κs τ k d = Σ_{j < d} eqb κs[j] τ · sg (height D[j] - k)

is the number of the first `d` columns of the colour `τ` whose height exceeds `k`: the weight
`λ(τ, k)` of the cell.

* `weightAt X H b Rc τ k q w` (condition (W) for one colour and one column): every degree `e ≤ H` at
  which the coefficient of the buffer `X` is not zero as a Gaussian rational satisfies
  `colourDigits b Rc τ k q e ≐ w`, that is `Σ_{a < q} eqb Rc[a] τ · dg b (pairT a k) e = w`.
* `weightClass X H b Rc q D κs d` (condition (W)): `weightAt` for the colour `Rc[a]` of every row
  `a < q` and every column ordinal `k ≤ H`, with the weight `cellWeight D κs Rc[a] k d`. It is a
  bounded formula in `X`.
* `tableWeighted T R H b Rc τ k q w`: every row `i < R` of the coefficient table `T` satisfies the
  condition of `weightAt` at its cells.

Proved, for arbitrary terms in an arbitrary context:

* `weight_of_support`: if all rows of two tables `M` and `B` satisfy `tableWeighted`, every buffer
  whose support lies in the union of the supports of the rows of `M` and of `B` (condition (S),
  `SourceCoefficientReductionSemiClass.supportWithin`) satisfies `weightAt`. In particular the
  condition is inherited by every combination of rows, because condition (S) is;
* `weight_of_smaller_support`: `weightAt` passes to every buffer whose nonzero coefficients are at
  degrees where a given buffer with `weightAt` has a nonzero coefficient or a second one has;
* `marking_table_weighted`: under the validity predicate, for a list `P` of `C` row selections that
  lie in the diagram, the coefficient table of the list at the diagram radix satisfies
  `tableWeighted` with the weight of the cell, for every colour `τ` and every column `k`;
* `source_class_weight_at`, `source_class_weight`: under the validity predicate, every buffer that
  satisfies condition (S) for the tables of the cell `(q, c)` satisfies `weightAt` for every colour
  and every column, hence `weightClass`. So (S) implies (W) for the rows of the class. The statements
  are unconditional under the validity predicate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueWeightClass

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
open LeanProofs.IPRA.Signum (sg)
open SourceCoefficientReductionCertificate (increasingTable subst_increasingTable)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon subst_markedHorizon markedTable subst_markedTable)
open SourceCoefficientReductionPivotDiagram (valid_fibre_coverage)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)
open SourceCoefficientReductionSemiClass
  (nonzeroBody nonzero_body_at rowCount supportCount supportWithin subst_supportWithin support_within_at)
open SourceCoefficientReductionSemiDiagram (diagram_row_coloured diagram_row_heights increasing_rows_valid)
open SourceCoefficientReductionUniqueFilling (filling_weight)
open SourceCoefficientReductionUniqueWeight
  (colourDigits subst_colourDigits weightPrefix weightData subst_weightData weightBody weight_body_at)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagramDegree marked_column_height)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials increasingFillings)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)
open TerminalFillingProductAction (height subst_height retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable
  (profile subst_profile familyAt rowColours subst_rowColours columnColours subst_columnColours)
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The weight of a cell -/

/-- The summand of the column `j`: the bit that the column has the colour `τ`, times the bit that
its height in the diagram exceeds `k`. -/
def cellTerm (D κs τ k j : PTm n) : PTm n := eqb (entry κs j) τ * sg (monus (height (entry D j)) k)

ipra_subst cellTerm [PTm.subst_mul, subst_eqb, subst_entry, PTm.subst_monus, subst_height,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The summand program of the weight of a cell, on the data of `weightPrefix`. -/
def cellBody : PTm 2 :=
  cellTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
    (var 0)

theorem cell_body_at (D κs τ k j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody j (weightData D κs τ k) ≐ cellTerm D κs τ k j := by
  simp only [cellBody, weightData, inst2, subst_cellTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) D (pairT κs (pairT τ k))
  have t2 := t1.sndE
  ipra_congr (cellTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair D (pairT κs (pairT τ k)), t1.fstE, t2.fstE, t2.sndE, .eqRefl j] using [subst_cellTerm]

/-- The number of the first `d` columns of the diagram `D` that have the colour `τ` and a height
above `k`. -/
def cellWeight (D κs τ k d : PTm n) : PTm n := ap2 (sumF cellBody) d (weightData D κs τ k)

ipra_subst cellWeight [subst_ap2, subst_weightData]

private theorem weight_term (D P d C i κs τ k j : PTm n) (hi : Γ ⊢[PRAAx] lt i C) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 weightBody j (weightData (entry (diagramPolynomials D P d C) i) κs τ k) ≐
      inst2 cellBody j (weightData D κs τ k) :=
  (weight_body_at _ κs τ k j).eqTrans
    ((congrMul (.eqRefl (eqb (entry κs j) τ))
      (Common.congrSg (congrMonus (marked_column_height D P d C i j hi hj) (.eqRefl k)))).eqTrans
      (cell_body_at D κs τ k j).eqSymm)

/-- The weight of a row of the selected-variable records of a marking is the weight of the cell. -/
theorem diagram_weight (D P d C i κs τ k : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] weightPrefix (entry (diagramPolynomials D P d C) i) κs τ k d ≐ cellWeight D κs τ k d := by
  apply sum_congr_bounded
  ipra_enter [hj] with [hi] using [subst_weightData, subst_diagramPolynomials, subst_entry, subst_lt]
  exact weight_term _ _ _ _ _ _ _ _ (var 0) hi hj

/-! ## Condition (W) for a buffer and for a table -/

/-- Every degree `e ≤ H` at which the coefficient of `X` is not zero as a Gaussian rational has the
multiplicity `w` of the variables of the colour `τ` and the column `k`. -/
def weightAt (X H b Rc τ k q w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q) (var 0) ≐ Syn.shift w)

ipra_subst weightAt [subst_up_shift', subst_lt, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero,
  subst_colourDigits, ConciseIPRA.PTm.subst_succ]

theorem weight_at (X H b Rc τ k q w e : PTm n) (h : Γ ⊢[PRAAx] weightAt X H b Rc τ k q w)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits b Rc τ k q e ≐ w := by
  ipra_elim h at e with [he, hx] using [weightAt, subst_neg, subst_recode, subst_exponentCoefficient,
    subst_qzero, subst_colourDigits, ConciseIPRA.PTm.subst_succ]

/-- Every cell `(i, e)`, `e ≤ H`, of the row `i` of the table `T` that is not zero as a Gaussian
rational is at a degree of the multiplicity `w`. -/
def rowWeighted (T H b Rc τ k q w i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    neg (recode (cell (Syn.shift T) (Syn.shift i) (var 0)) ≐ qzero) ⟶
    colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q) (var 0) ≐ Syn.shift w)

/-- Every one of the first `R` rows of the table `T` satisfies `rowWeighted`. -/
def tableWeighted (T R H b Rc τ k q w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶
    rowWeighted (Syn.shift T) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k)
      (Syn.shift q) (Syn.shift w) (var 0))

ipra_subst rowWeighted [subst_up_shift', subst_lt, subst_neg, subst_recode, subst_cell, subst_qzero,
  subst_colourDigits, ConciseIPRA.PTm.subst_succ]
ipra_subst tableWeighted [subst_up_shift', subst_lt, subst_rowWeighted]

theorem table_weighted_at (T R H b Rc τ k q w i e : PTm n) (h : Γ ⊢[PRAAx] tableWeighted T R H b Rc τ k q w)
    (hi : Γ ⊢[PRAAx] lt i R) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hx : Γ ⊢[PRAAx] neg (recode (cell T i e) ≐ qzero)) : Γ ⊢[PRAAx] colourDigits b Rc τ k q e ≐ w := by
  have row : Γ ⊢[PRAAx] rowWeighted T H b Rc τ k q w i := by
    ipra_elim h at i with [hi] using [tableWeighted, subst_rowWeighted]
  ipra_elim row at e with [he, hx] using [rowWeighted, subst_neg, subst_recode, subst_cell, subst_qzero,
    subst_colourDigits, ConciseIPRA.PTm.subst_succ]

/-! ## Condition (S) gives condition (W) -/

private theorem count_term_zero (T R H b Rc τ k q w e i : PTm n)
    (h : Γ ⊢[PRAAx] tableWeighted T R H b Rc τ k q w) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hne : Γ ⊢[PRAAx] neg (colourDigits b Rc τ k q e ≐ w)) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] inst2 nonzeroBody i (pairT T e) ≐ zero := by
  have null : Γ ⊢[PRAAx] recode (cell T i e) ≐ qzero :=
    .orE (eq_or_ne (recode (cell T i e)) qzero) Prf.hyp0
      (.botE _ (.impE hne.wk (table_weighted_at T R H b Rc τ k q w i e h.wk hi.wk he.wk Prf.hyp0)))
  exact (nonzero_body_at T e i).eqTrans ((congrMonus (.eqRefl one) (eqb_of_eq null)).eqTrans (monus_self one))

/-- At a degree whose multiplicity is not `w`, no row of a table with `tableWeighted` has a nonzero
cell. -/
private theorem count_zero (T R H b Rc τ k q w e : PTm n)
    (h : Γ ⊢[PRAAx] tableWeighted T R H b Rc τ k q w) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hne : Γ ⊢[PRAAx] neg (colourDigits b Rc τ k q e ≐ w)) : Γ ⊢[PRAAx] rowCount T R e ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [h, he, hne] using [subst_tableWeighted, subst_lt, subst_neg, subst_colourDigits,
    subst_pairT, ConciseIPRA.PTm.subst_succ]
  exact count_term_zero _ _ _ _ _ _ _ _ _ _ (var 0) h he hne hi

private theorem weight_of_support_at (X H M B R N b Rc τ k q w e : PTm n)
    (support : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (left : Γ ⊢[PRAAx] tableWeighted M R H b Rc τ k q w) (right : Γ ⊢[PRAAx] tableWeighted B N H b Rc τ k q w)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits b Rc τ k q e ≐ w := by
  refine .orE (eq_or_ne (colourDigits b Rc τ k q e) w) Prf.hyp0 ?_
  have hne : neg (colourDigits b Rc τ k q e ≐ w) :: Γ ⊢[PRAAx] neg (colourDigits b Rc τ k q e ≐ w) := Prf.hyp0
  have none : neg (colourDigits b Rc τ k q e ≐ w) :: Γ ⊢[PRAAx] supportCount M B R N e ≐ zero :=
    (congrAdd (count_zero M R H b Rc τ k q w e left.wk he.wk hne)
      (count_zero B N H b Rc τ k q w e right.wk he.wk hne)).eqTrans (add_zero zero)
  exact .botE _ (.impE (support_within_at X H M B R N e support.wk he.wk hx.wk) none)

/-- If all rows of the tables `M` and `B` satisfy the weight condition, every buffer whose support
lies in the union of the supports of their rows satisfies it. -/
theorem weight_of_support (X H M B R N b Rc τ k q w : PTm n)
    (support : Γ ⊢[PRAAx] supportWithin X H M B R N)
    (left : Γ ⊢[PRAAx] tableWeighted M R H b Rc τ k q w) (right : Γ ⊢[PRAAx] tableWeighted B N H b Rc τ k q w) :
    Γ ⊢[PRAAx] weightAt X H b Rc τ k q w := by
  unfold weightAt
  ipra_enter [he, hx] with [support, left, right] using [subst_supportWithin, subst_tableWeighted, subst_neg,
    subst_recode, subst_exponentCoefficient, subst_qzero, subst_colourDigits, ConciseIPRA.PTm.subst_succ]
  exact weight_of_support_at _ _ _ _ _ _ _ _ _ _ _ _ (var 0) support left right he hx

/-- Every degree `e ≤ H` with a nonzero coefficient of `Z` is a degree with a nonzero coefficient of
`X` or of `Y`, as Gaussian rationals. -/
def supportCovered (Z X Y H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    neg (recode (exponentCoefficient (Syn.shift Z) (Syn.shift H) (var 0)) ≐ qzero) ⟶
    (neg (recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (var 0)) ≐ qzero) ⋎
      neg (recode (exponentCoefficient (Syn.shift Y) (Syn.shift H) (var 0)) ≐ qzero)))

ipra_subst supportCovered [subst_up_shift', subst_lt, subst_neg, subst_recode, subst_exponentCoefficient,
  subst_qzero, ConciseIPRA.PTm.subst_succ]

theorem support_covered_at (Z X Y H e : PTm n) (h : Γ ⊢[PRAAx] supportCovered Z X Y H)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (hz : Γ ⊢[PRAAx] neg (recode (exponentCoefficient Z H e) ≐ qzero)) :
    Γ ⊢[PRAAx] neg (recode (exponentCoefficient X H e) ≐ qzero) ⋎
      neg (recode (exponentCoefficient Y H e) ≐ qzero) := by
  ipra_elim h at e with [he, hz] using [supportCovered, subst_neg, subst_recode, subst_exponentCoefficient,
    subst_qzero, ConciseIPRA.PTm.subst_succ]

/-- The weight condition passes to every buffer whose support lies in the union of the supports of
two buffers that satisfy it. -/
theorem weight_of_smaller_support (Z X Y H b Rc τ k q w : PTm n)
    (covered : Γ ⊢[PRAAx] supportCovered Z X Y H) (hX : Γ ⊢[PRAAx] weightAt X H b Rc τ k q w)
    (hY : Γ ⊢[PRAAx] weightAt Y H b Rc τ k q w) : Γ ⊢[PRAAx] weightAt Z H b Rc τ k q w := by
  unfold weightAt
  ipra_enter [he, hz] with [covered, hX, hY] using [subst_supportCovered, subst_weightAt, subst_neg, subst_recode,
    subst_exponentCoefficient, subst_qzero, subst_colourDigits, ConciseIPRA.PTm.subst_succ]
  exact .orE (support_covered_at _ _ _ _ (var 0) covered he hz)
    (weight_at _ _ _ _ _ _ _ _ (var 0) hX.wk he.wk Prf.hyp0)
    (weight_at _ _ _ _ _ _ _ _ (var 0) hY.wk he.wk Prf.hyp0)

/-! ## The coefficient tables of a valid source diagram -/

private theorem marking_cell_weight (D U S r c q P C H τ k i e : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C)
    (he : Γ ⊢[PRAAx] lt e (succ H))
    (hx : Γ ⊢[PRAAx] neg (recode (cell (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
      (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H) i e) ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q e ≐
      cellWeight D (columnColours S) τ k (columnCount (profile S r c)) := by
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
  exact (filling_weight (entry (diagramPolynomials D P (columnCount (profile S r c)) C) i)
      (TerminalFillingMarkedPairedRows.markedSourceRows D P U (columnCount (profile S r c)) i) (rowColours S)
      (columnColours S) q (columnCount (profile S r c)) (succ (diagramDegree D (columnCount (profile S r c)))) τ k
      (columnCount (profile S r c)) e
      (diagram_row_coloured D P U S r c q C i valid.andE₂.andE₁ valid.andE₂.andE₂.andE₁
        valid.andE₂.andE₂.andE₂.andE₂ marking hi)
      (diagram_row_heights D P (columnCount (profile S r c)) C i hi) (le_refl _) support).eqTrans
    (diagram_weight D P (columnCount (profile S r c)) C i (columnColours S) τ k hi)

private theorem marking_row_weighted (D U S r c q P C H τ k i : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] rowWeighted
      (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H)
      H (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q
      (cellWeight D (columnColours S) τ k (columnCount (profile S r c))) i := by
  unfold rowWeighted
  ipra_enter [he, hx] with [valid, marking, hi] using [subst_sourceInputsValid, subst_markedRowsValid, subst_lt,
    subst_neg, subst_recode, subst_cell, subst_qzero, subst_coefficientTable, subst_diagramPolynomials,
    subst_diagramRadix, subst_columnCount, subst_profile, subst_rowColours, subst_columnColours,
    subst_colourDigits, subst_cellWeight, ConciseIPRA.PTm.subst_succ]
  exact marking_cell_weight _ _ _ _ _ _ _ _ _ _ _ _ (var 0) valid marking hi he hx

/-- Under the validity predicate, for a list `P` of `C` row selections that lie in the diagram: at
the diagram radix, every nonzero cell of the coefficient table of the list is at a degree whose
multiplicity of the variables of the colour `τ` and the column `k` is the weight of the cell. -/
theorem marking_table_weighted (D U S r c q P C H τ k : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile S r c)) C) :
    Γ ⊢[PRAAx] tableWeighted
      (coefficientTable (diagramPolynomials D P (columnCount (profile S r c)) C)
        (diagramRadix D (columnCount (profile S r c))) (columnCount (profile S r c)) C H)
      C H (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q
      (cellWeight D (columnColours S) τ k (columnCount (profile S r c))) := by
  unfold tableWeighted
  ipra_enter [hi] with [valid, marking] using [subst_sourceInputsValid, subst_markedRowsValid, subst_lt,
    subst_rowWeighted, subst_coefficientTable, subst_diagramPolynomials, subst_diagramRadix, subst_columnCount,
    subst_profile, subst_rowColours, subst_columnColours, subst_cellWeight]
  exact marking_row_weighted _ _ _ _ _ _ _ _ _ _ _ (var 0) valid marking hi

/-! ## Condition (W) for the rows of the class -/

/-- Under the validity predicate of the source inputs, a buffer that satisfies condition (S) for the
tables of the cell `(q, c)` satisfies condition (W) for every colour `τ` and every column ordinal
`k`: at every degree with a nonzero coefficient, the digits at the labels `pairT a k` of the rows
`a < q` of the colour `τ` add up to the weight `cellWeight D (columnColours S) τ k d` of the cell. -/
theorem source_class_weight_at (D U S r c q X τ k : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] supportWithin X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))) :
    Γ ⊢[PRAAx] weightAt X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q
      (cellWeight D (columnColours S) τ k (columnCount (profile S r c))) :=
  weight_of_support X _ _ _ _ _ (diagramRadix D (columnCount (profile S r c))) (rowColours S) τ k q _ support
    (marking_table_weighted D U S r c q (increasingFillings D (columnCount (profile S r c)))
      (retainedFillingCount D (columnCount (profile S r c))) _ τ k valid
      (increasing_rows_valid D (columnCount (profile S r c)) valid.andE₂.andE₁))
    (marking_table_weighted D U S r c q (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
      (length (familyAt S q c)) _ τ k valid
      (raw_fibre_marking_valid D U (familyAt S q c) (columnCount (profile S r c))
        (valid_fibre_coverage D U S r c q valid)))

/-- Condition (W) for the colour of the row `a` at every column ordinal `k ≤ H`. -/
def weightRow (X H b Rc q D κs d a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift H)) ⟶
    weightAt (Syn.shift X) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (entry (Syn.shift Rc) (Syn.shift a)) (var 0)
      (Syn.shift q)
      (cellWeight (Syn.shift D) (Syn.shift κs) (entry (Syn.shift Rc) (Syn.shift a)) (var 0) (Syn.shift d)))

/-- Condition (W): for the colour `Rc[a]` of every row `a < q` and every column ordinal `k ≤ H`, at
every degree with a nonzero coefficient of `X` the digits at the labels `pairT a' k` of the rows
`a' < q` of that colour add up to the weight of the cell. -/
def weightClass (X H b Rc q D κs d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    weightRow (Syn.shift X) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (Syn.shift D) (Syn.shift κs)
      (Syn.shift d) (var 0))

ipra_subst weightRow [subst_up_shift', subst_lt, subst_weightAt, subst_cellWeight, subst_entry,
  ConciseIPRA.PTm.subst_succ]
ipra_subst weightClass [subst_up_shift', subst_lt, subst_weightRow]

theorem weight_class_at (X H b Rc q D κs d a k : PTm n) (h : Γ ⊢[PRAAx] weightClass X H b Rc q D κs d)
    (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt k (succ H)) :
    Γ ⊢[PRAAx] weightAt X H b Rc (entry Rc a) k q (cellWeight D κs (entry Rc a) k d) := by
  have row : Γ ⊢[PRAAx] weightRow X H b Rc q D κs d a := by
    ipra_elim h at a with [ha] using [weightClass, subst_weightRow]
  ipra_elim row at k with [hk] using [weightRow, subst_weightAt, subst_cellWeight, subst_entry,
    ConciseIPRA.PTm.subst_succ]

private theorem source_class_weight_row (D U S r c q X a : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] supportWithin X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))) :
    Γ ⊢[PRAAx] weightRow X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) q D (columnColours S)
      (columnCount (profile S r c)) a := by
  unfold weightRow
  ipra_enter [hk] with [valid, support] using [subst_sourceInputsValid, subst_supportWithin, subst_markedHorizon,
    subst_increasingTable, subst_markedTable, subst_rawFibreMarking, subst_familyAt, subst_length,
    subst_columnCount, subst_profile, subst_diagramRadix, subst_rowColours, subst_columnColours,
    subst_retainedFillingCount, subst_entry, subst_weightAt, subst_cellWeight, subst_weightRow, subst_lt]
  exact source_class_weight_at _ _ _ _ _ _ _ _ (var 0) valid support

/-- Under the validity predicate of the source inputs, condition (S) for the tables of the cell
`(q, c)` implies condition (W) with the weight of the cell. -/
theorem source_class_weight (D U S r c q X : PTm n) (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (support : Γ ⊢[PRAAx] supportWithin X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c))) (length (familyAt S q c))) :
    Γ ⊢[PRAAx] weightClass X
      (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (diagramRadix D (columnCount (profile S r c))) (rowColours S) q D (columnColours S)
      (columnCount (profile S r c)) := by
  unfold weightClass
  ipra_enter [ha] with [valid, support] using [subst_sourceInputsValid, subst_supportWithin, subst_markedHorizon,
    subst_increasingTable, subst_markedTable, subst_rawFibreMarking, subst_familyAt, subst_length,
    subst_columnCount, subst_profile, subst_diagramRadix, subst_rowColours, subst_columnColours,
    subst_retainedFillingCount, subst_entry, subst_weightAt, subst_cellWeight, subst_weightRow, subst_lt]
  exact source_class_weight_row _ _ _ _ _ _ _ (var 0) valid support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueWeightClass
