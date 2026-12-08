import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiClass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiSpan
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionExpansionRows

/-!
# Uniqueness in the class gives the row expansions

Let `M` (with `R` rows) and `B` (with `N` rows) be coefficient tables on the columns `0, …, H`, and
let `V` be a table with the rows `0, …, H` and `N` columns such that `B · V` is the identity
(`identityCells (rightMap B V N (H + 1) N) N`). For a row `i < R` put `A = M · V` and

    Z = M[i] - (A · B)[i],

the row `i` of `residual M (A · B) R (H + 1)`.

Proved, for arbitrary terms in an arbitrary context:

* `residual_killed`, `residual_raised`: if the column-raising derivations kill the buffers of all
  rows of `M` and of `B` (`tableKilled`), they kill the buffer of `Z`: condition (R);
* `residual_supported`: the buffer of `Z` satisfies condition (S) of
  `SourceCoefficientReductionSemiClass`;
* `residual_annihilated`: the buffer of `Z` is annihilated by `V`, because `(A · B) · V = A`;
* `expansion_of_residual_zero`: if the buffer of `Z` is null, the row `i` of `M` is the row `i` of
  `A · B`;
* `expansion_rows_of_uniqueness`: hence, under `tableKilled` for `M` and for `B`, the hypothesis
  `SourceCoefficientReductionSemiClass.uniqueness H b Rc q M B R N V` gives
  `SourceCoefficientReductionExpansionRows.expansionRows M B R (H + 1) N`.

The last statement is conditional on `uniqueness` and on the two `tableKilled` hypotheses; the latter
are proved for the tables of a valid source diagram in `SourceCoefficientReductionSemiReduction`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiResidual

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qone subst_qone qzero_canonical qadd_congr qmul_congr qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (distribute_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (zeroTerms sum_zero_of_terms scalarBody scalarData subst_scalarData scalar_body_at scalarDot minusOne
    subst_minusOne negative_as_minusOne)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells subst_identityCells)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_canonical recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionExpansionRows (coordinate_at expansionRows expansion_rows_of_agreement)
open SourceCoefficientReductionSemiClass
  (supportCount subst_supportCount cell_zero_of_count supportWithin raisedAt raisedClass semiClass pairing
    subst_pairing pairingData subst_pairingData pairingBody pairing_body_at pairingTerm annihilated uniqueness
    subst_uniqueness uniqueness_at rowNull subst_rowNull row_null_at)
open SourceCoefficientReductionSemiColumn
  (rowVanishes subst_rowVanishes vanishes_at columnDerived columnData subst_columnData colourBody labelBody)
open SourceCoefficientReductionSemiEuler (leftData rightData left_data_at right_data_at sum_pair_add)
open SourceCoefficientReductionSemiLinear (combinationRow derived_combination_vanishes)
open SourceCoefficientReductionSemiRowBuffer (rowBuffer subst_rowBuffer row_buffer_inside)
open SourceCoefficientReductionSemiSpan (rowsKilled subst_rowsKilled rows_killed_at span_killed)
open TerminalWeylCoefficientSplit (equalRow subst_equalRow coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody

/-! ## The residual table -/

/-- The cell `(i, e)` of the residual: the cell of `M` minus the cell of `Y`, written as a
combination with the coefficients one and minus one. -/
def residualCell (M Y i e : PTm n) : PTm n := qadd (qmul qone (cell M i e)) (qmul minusOne (cell Y i e))

ipra_subst residualCell [GaussianRationalHorner.subst_qadd, GaussianRationalHorner.subst_qmul, subst_cell,
  subst_qone, subst_minusOne]

/-- The cell program of the residual table. -/
def residualBody : PTm 3 := residualCell (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

/-- The table with `R` rows and `L` columns of the differences of the cells of `M` and `Y`. -/
def residual (M Y R L : PTm n) : PTm n := table residualBody R L (pairT M Y)

ipra_subst residual [subst_table, subst_pairT]

theorem residual_at (M Y R L i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (he : Γ ⊢[PRAAx] lt e L) :
    Γ ⊢[PRAAx] cell (residual M Y R L) i e ≐ residualCell M Y i e := by
  refine (table_lookup residualBody R L (pairT M Y) i e hi he).eqTrans ?_
  simp only [residualBody, subst_residualCell, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (residualCell (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair M Y, snd_pair M Y, .eqRefl i, .eqRefl e] using [subst_residualCell]

/-- The coefficient of degree `e ≤ H` of the buffer of a row of the residual. -/
theorem residual_coefficient (M Y R H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (he : Γ ⊢[PRAAx] lt e (succ H)) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer (residual M Y R (succ H)) i H) H e ≐ residualCell M Y i e :=
  (row_buffer_inside _ i H e (Order.le_of_lt_succ he)).eqTrans (residual_at M Y R (succ H) i e hi he)

/-! ## Condition (R) -/

private theorem combination_cell (M Y R H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (he : Γ ⊢[PRAAx] lt e (succ H)) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer (residual M Y R (succ H)) i H) H e ≐
      qadd (qmul qone (exponentCoefficient (rowBuffer M i H) H e))
        (qmul minusOne (exponentCoefficient (rowBuffer Y i H) H e)) :=
  (residual_coefficient M Y R H i e hi he).eqTrans
    (qadd_congr (qmul_congr (.eqRefl _) (row_buffer_inside M i H e (Order.le_of_lt_succ he)).eqSymm)
      (qmul_congr (.eqRefl _) (row_buffer_inside Y i H e (Order.le_of_lt_succ he)).eqSymm))

/-- The buffer of a row of the residual is the combination of the buffers of the rows of `M` and of
`Y` with the coefficients one and minus one. -/
theorem residual_combination (M Y R H i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] combinationRow (rowBuffer (residual M Y R (succ H)) i H) (rowBuffer M i H) (rowBuffer Y i H) H
      qone minusOne := by
  unfold combinationRow
  ipra_enter [he] with [hi] using [subst_rowBuffer, subst_residual, subst_qone, subst_minusOne, subst_lt,
    ConciseIPRA.PTm.subst_succ]
  exact combination_cell _ _ _ _ _ (var 0) hi he

/-- If the column-raising derivation of the colour `τ` and the column `k` kills the buffer of the row
`i` of `M` and the buffers of all rows of `B`, it kills the buffer of the row `i` of the residual of
`M` and a combination `A · B`. -/
theorem residual_killed (A B M R N H b Rc τ k q i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (hM : Γ ⊢[PRAAx] rowVanishes (columnDerived (rowBuffer M i H) H b Rc τ k q) H)
    (hB : Γ ⊢[PRAAx] rowsKilled colourBody labelBody shiftBody B H b (columnData b Rc τ k) q N) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived (rowBuffer (residual M (rightMap A B R N (succ H)) R (succ H)) i H) H b Rc τ k q) H :=
  derived_combination_vanishes colourBody labelBody shiftBody _ _ _ H b (columnData b Rc τ k) q qone minusOne
    (residual_combination M (rightMap A B R N (succ H)) R H i hi) hM
    (span_killed colourBody labelBody shiftBody A B R N H b (columnData b Rc τ k) q i hi hB)

/-- For the colour `τ` and every column ordinal `k`, the column-raising derivation over the rows
below `q` kills the buffer of every one of the first `R` rows of the table `T`. -/
def tableKilledAt (T H b Rc q R τ : PTm n) : Fm PTm n :=
  .all (rowsKilled colourBody labelBody shiftBody (Syn.shift T) (Syn.shift H) (Syn.shift b)
    (columnData (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (var 0)) (Syn.shift q) (Syn.shift R))

/-- For every colour and every column ordinal, the column-raising derivation over the rows below `q`
kills the buffer of every one of the first `R` rows of the table `T`. -/
def tableKilled (T H b Rc q R : PTm n) : Fm PTm n :=
  .all (tableKilledAt (Syn.shift T) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (Syn.shift R) (var 0))

ipra_subst tableKilledAt [subst_up_shift', subst_rowsKilled, subst_columnData]
ipra_subst tableKilled [subst_up_shift', subst_tableKilledAt]

theorem table_killed_at (T H b Rc q R τ k : PTm n) (h : Γ ⊢[PRAAx] tableKilled T H b Rc q R) :
    Γ ⊢[PRAAx] rowsKilled colourBody labelBody shiftBody T H b (columnData b Rc τ k) q R := by
  have at_colour : Γ ⊢[PRAAx] tableKilledAt T H b Rc q R τ := by
    ipra_elim h at τ using [tableKilled, subst_tableKilledAt]
  ipra_elim at_colour at k using [tableKilledAt, subst_rowsKilled, subst_columnData]

private theorem residual_raised_at (A B M R N H b Rc q i a : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (mKilled : Γ ⊢[PRAAx] tableKilled M H b Rc q R) (bKilled : Γ ⊢[PRAAx] tableKilled B H b Rc q N) :
    Γ ⊢[PRAAx] raisedAt (rowBuffer (residual M (rightMap A B R N (succ H)) R (succ H)) i H) H b Rc q a := by
  unfold raisedAt
  ipra_enter [hk] with [hi, mKilled, bKilled] using [subst_tableKilled, subst_rowBuffer, subst_residual,
    subst_rightMap, subst_lt, subst_entry, ConciseIPRA.PTm.subst_succ]
  exact residual_killed _ _ _ _ _ _ _ _ _ (var 0) _ _ hi
    (rows_killed_at colourBody labelBody shiftBody _ _ _ _ _ _ _ (table_killed_at _ _ _ _ _ _ _ (var 0) mKilled) hi)
    (table_killed_at _ _ _ _ _ _ _ (var 0) bKilled)

/-- Condition (R) for the buffer of a row of the residual of `M` and a combination `A · B`. -/
theorem residual_raised (A B M R N H b Rc q i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (mKilled : Γ ⊢[PRAAx] tableKilled M H b Rc q R) (bKilled : Γ ⊢[PRAAx] tableKilled B H b Rc q N) :
    Γ ⊢[PRAAx] raisedClass (rowBuffer (residual M (rightMap A B R N (succ H)) R (succ H)) i H) H b Rc q := by
  unfold raisedClass
  ipra_enter [ha] with [hi, mKilled, bKilled] using [subst_tableKilled, subst_rowBuffer, subst_residual,
    subst_rightMap, subst_lt, ConciseIPRA.PTm.subst_succ]
  exact residual_raised_at _ _ _ _ _ _ _ _ _ _ (var 0) hi mKilled bKilled

/-! ## Condition (S) -/

private theorem zero_sum : Γ ⊢[PRAAx] qadd (qzero : PTm n) qzero ≐ qzero := qzero_add _ qzero_canonical

private theorem dot_zero_term (A B N i e s : PTm n) (hs : Γ ⊢[PRAAx] lt s N)
    (h : Γ ⊢[PRAAx] SourceCoefficientReductionSemiClass.rowCount B N e ≐ zero) :
    Γ ⊢[PRAAx] inst2 scalarBody s (scalarData A B i e) ≐ qzero :=
  (scalar_body_at A B i e s).eqTrans
    ((GaussianRationalSyntheticCoefficientValues.qmul_recode_right _ _).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (cell_zero_of_count B N e s hs h)).eqTrans (qmul_zero_right _)))

private theorem dot_zero_of_count (A B N i e : PTm n)
    (h : Γ ⊢[PRAAx] SourceCoefficientReductionSemiClass.rowCount B N e ≐ zero) :
    Γ ⊢[PRAAx] scalarDot A B N i e ≐ qzero := by
  refine sum_zero_of_terms scalarBody N (scalarData A B i e) ?_
  unfold zeroTerms
  ipra_enter [hs] with [h] using [subst_scalarData, SourceCoefficientReductionSemiClass.subst_rowCount]
  exact dot_zero_term _ _ _ _ _ (var 0) hs h

private theorem residual_zero_of_count (A B M R N H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (he : Γ ⊢[PRAAx] lt e (succ H)) (h : Γ ⊢[PRAAx] supportCount M B R N e ≐ zero) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer (residual M (rightMap A B R N (succ H)) R (succ H)) i H) H e ≐
      qzero := by
  have m0 := cell_zero_of_count M R e i hi (Common.add_eq_zero_left h)
  have y0 : Γ ⊢[PRAAx] cell (rightMap A B R N (succ H)) i e ≐ qzero :=
    (right_map_cell A B R N (succ H) i e hi he).eqTrans (dot_zero_of_count A B N i e (Common.add_eq_zero_right h))
  exact (residual_coefficient M _ R H i e hi he).eqTrans
    ((qadd_congr ((GaussianRationalFiniteProduct.raw_one_left (cell M i e)).eqTrans m0)
      ((qmul_congr (.eqRefl _) y0).eqTrans (qmul_zero_right _))).eqTrans zero_sum)

private theorem residual_supported_at (A B M R N H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (he : Γ ⊢[PRAAx] lt e (succ H))
    (hx : Γ ⊢[PRAAx] neg (recode (exponentCoefficient
      (rowBuffer (residual M (rightMap A B R N (succ H)) R (succ H)) i H) H e) ≐ qzero)) :
    Γ ⊢[PRAAx] neg (supportCount M B R N e ≐ zero) :=
  .impI (.impE hx.wk ((recode_congr (residual_zero_of_count A B M R N H i e hi.wk he.wk Prf.hyp0)).eqTrans
    (recode_eq qzero qzero_canonical)))

/-- Condition (S) for the buffer of a row of the residual of `M` and a combination `A · B`. -/
theorem residual_supported (A B M R N H i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] supportWithin (rowBuffer (residual M (rightMap A B R N (succ H)) R (succ H)) i H) H M B R N := by
  unfold supportWithin
  ipra_enter [he, hx] with [hi] using [subst_rowBuffer, subst_residual, subst_rightMap, subst_supportCount,
    subst_lt, subst_neg, subst_recode, subst_exponentCoefficient, subst_qzero, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact residual_supported_at _ _ _ _ _ _ _ (var 0) hi he hx

/-! ## The pairing with a right inverse -/

private theorem pairing_term (M Y V R H i s c : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (hc : Γ ⊢[PRAAx] lt c (succ H)) :
    Γ ⊢[PRAAx] inst2 pairingBody c (pairingData (rowBuffer (residual M Y R (succ H)) i H) H V s) ≐
      qadd
        (inst2 (leftData (multiplyBody scalarBody)) c
          (pairT (pairT qone (scalarData M V i s)) (pairT minusOne (scalarData Y V i s))))
        (inst2 (rightData (multiplyBody scalarBody)) c
          (pairT (pairT qone (scalarData M V i s)) (pairT minusOne (scalarData Y V i s)))) := by
  have value : Γ ⊢[PRAAx] pairingTerm (rowBuffer (residual M Y R (succ H)) i H) H V s c ≐
      qadd (qmul qone (qmul (cell M i c) (cell V c s))) (qmul minusOne (qmul (cell Y i c) (cell V c s))) := by
    unfold pairingTerm
    exact (qmul_congr (residual_coefficient M Y R H i c hi hc) (.eqRefl _)).eqTrans
      ((distribute_right _ _ _).eqTrans (qadd_congr (qmul_associative _ _ _) (qmul_associative _ _ _)))
  exact (pairing_body_at _ H V s c).eqTrans
    (value.eqTrans
      (qadd_congr
        ((left_data_at _ _ _ c).eqTrans
          ((multiply_body_at scalarBody qone c _).eqTrans (qmul_congr (.eqRefl _) (scalar_body_at M V i s c))))
        ((right_data_at _ _ _ c).eqTrans
          ((multiply_body_at scalarBody minusOne c _).eqTrans
            (qmul_congr (.eqRefl _) (scalar_body_at Y V i s c))))).eqSymm)

/-- The pairing of the buffer of a row of the residual with a column of `V` is the difference of the
two products with that column. -/
theorem residual_pairing (M Y V R H i s : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] pairing (rowBuffer (residual M Y R (succ H)) i H) H V s ≐
      qadd (qmul qone (scalarDot M V (succ H) i s)) (qmul minusOne (scalarDot Y V (succ H) i s)) := by
  have terms : Γ ⊢[PRAAx] termsEqual pairingBody
      (GaussianRationalFiniteSum.addBody (leftData (multiplyBody scalarBody)) (rightData (multiplyBody scalarBody)))
      (succ H) (pairingData (rowBuffer (residual M Y R (succ H)) i H) H V s)
      (pairT (pairT qone (scalarData M V i s)) (pairT minusOne (scalarData Y V i s))) := by
    unfold termsEqual
    ipra_enter [hc] with [hi] using [subst_pairingData, subst_rowBuffer, subst_residual, subst_pairT,
      subst_scalarData, subst_qone, subst_minusOne, subst_lt, ConciseIPRA.PTm.subst_succ]
    exact pairing_term _ _ _ _ _ _ _ (var 0) hi hc
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((sum_pair_add (multiplyBody scalarBody) (multiplyBody scalarBody) (succ H) (pairT qone (scalarData M V i s))
      (pairT minusOne (scalarData Y V i s))).eqSymm.eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_multiply scalarBody qone (succ H) _)
        (GaussianRationalFiniteSum.sum_multiply scalarBody minusOne (succ H) _)))

private theorem equal_row_refl (Y L i : PTm n) : Γ ⊢[PRAAx] equalRow Y Y L i := by
  unfold equalRow
  ipra_enter [he]
  exact .eqRefl _

private theorem residual_pairing_zero (M B V R N H i s : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (hs : Γ ⊢[PRAAx] lt s N) (inverse : Γ ⊢[PRAAx] identityCells (rightMap B V N (succ H) N) N) :
    Γ ⊢[PRAAx] pairing
      (rowBuffer (residual M (rightMap (rightMap M V R (succ H) N) B R N (succ H)) R (succ H)) i H) H V s ≐
        qzero := by
  let A := rightMap M V R (succ H) N
  let Y := rightMap A B R N (succ H)
  have left : Γ ⊢[PRAAx] scalarDot M V (succ H) i s ≐ cell A i s := (right_map_cell M V R (succ H) N i s hi hs).eqSymm
  have right : Γ ⊢[PRAAx] scalarDot Y V (succ H) i s ≐ recode (cell A i s) :=
    (right_map_cell Y V R (succ H) N i s hi hs).eqSymm.eqTrans
      (coordinate_at Y B V A R (succ H) N i s inverse hi (equal_row_refl Y (succ H) i) hs)
  exact (residual_pairing M Y V R H i s hi).eqTrans
    ((qadd_congr
      ((qmul_congr (.eqRefl _) left).eqTrans (GaussianRationalFiniteProduct.raw_one_left (cell A i s)))
      ((qmul_congr (.eqRefl _) right).eqTrans (negative_as_minusOne (recode (cell A i s))).eqSymm)).eqTrans
      (GaussianCoefficientNormOrder.qsub_self (recode (cell A i s))))

/-- If `B · V` is the identity, the buffer of every row of the residual of `M` and `(M · V) · B` is
annihilated by `V`. -/
theorem residual_annihilated (M B V R N H i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (inverse : Γ ⊢[PRAAx] identityCells (rightMap B V N (succ H) N) N) :
    Γ ⊢[PRAAx] annihilated
      (rowBuffer (residual M (rightMap (rightMap M V R (succ H) N) B R N (succ H)) R (succ H)) i H) H V N := by
  unfold annihilated
  ipra_enter [hs] with [hi, inverse] using [subst_identityCells, subst_rightMap, subst_pairing, subst_rowBuffer,
    subst_residual, subst_lt, subst_qzero, ConciseIPRA.PTm.subst_succ]
  exact residual_pairing_zero _ _ _ _ _ _ _ (var 0) hi hs inverse

/-! ## A zero residual is an expansion -/

private theorem equal_of_residual_zero (m y : PTm n)
    (h : Γ ⊢[PRAAx] qadd (qmul qone m) (qmul minusOne y) ≐ qzero) : Γ ⊢[PRAAx] recode y ≐ recode m := by
  have difference : Γ ⊢[PRAAx] qadd (recode m) (qnegative y) ≐ qzero :=
    (qadd_congr (GaussianRationalFiniteProduct.raw_one_left m).eqSymm (negative_as_minusOne y)).eqTrans h
  have cancel : Γ ⊢[PRAAx] qadd (qnegative y) y ≐ qzero :=
    (GaussianReciprocalHorner.qadd_commutative _ _).eqTrans (GaussianCoefficientNormOrder.qsub_self y)
  have start : Γ ⊢[PRAAx] recode y ≐ qadd (qadd (recode m) (qnegative y)) y :=
    qadd_congr difference.eqSymm (.eqRefl y)
  exact start.eqTrans
    ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
      ((qadd_congr (.eqRefl _) cancel).eqTrans
        (GaussianRationalLinearProduct.qadd_zero_right _ (recode_canonical m))))

private theorem expansion_cell (M Y R H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (he : Γ ⊢[PRAAx] lt e (succ H))
    (zero : Γ ⊢[PRAAx] rowNull (rowBuffer (residual M Y R (succ H)) i H) H) :
    Γ ⊢[PRAAx] recode (cell Y i e) ≐ recode (cell M i e) :=
  equal_of_residual_zero _ _
    ((recode_eq _ (GaussianRationalHorner.qadd_canonical _ _)).eqSymm.eqTrans
      ((recode_congr (residual_coefficient M Y R H i e hi he)).eqSymm.eqTrans (row_null_at _ H e zero he)))

/-- If the buffer of the row `i` of the residual of `M` and `Y` is null, the rows `i` of `Y` and of
`M` have the same canonical cells. -/
theorem expansion_of_residual_zero (M Y R H i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (zero : Γ ⊢[PRAAx] rowNull (rowBuffer (residual M Y R (succ H)) i H) H) :
    Γ ⊢[PRAAx] equalRow Y M (succ H) i := by
  unfold equalRow
  ipra_enter [he] with [hi, zero] using [subst_rowNull, subst_rowBuffer, subst_residual, subst_lt,
    ConciseIPRA.PTm.subst_succ]
  exact expansion_cell _ _ _ _ _ (var 0) hi he zero

/-! ## The reduction -/

/-- One row of the expansion from uniqueness in the class. -/
theorem expansion_row_of_uniqueness (M B V R N H b Rc q i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (inverse : Γ ⊢[PRAAx] identityCells (rightMap B V N (succ H) N) N)
    (mKilled : Γ ⊢[PRAAx] tableKilled M H b Rc q R) (bKilled : Γ ⊢[PRAAx] tableKilled B H b Rc q N)
    (unique : Γ ⊢[PRAAx] uniqueness H b Rc q M B R N V) :
    Γ ⊢[PRAAx] equalRow (rightMap (rightMap M V R (succ H) N) B R N (succ H)) M (succ H) i :=
  expansion_of_residual_zero M _ R H i hi
    (uniqueness_at H b Rc q M B R N V _ unique
      ((residual_supported (rightMap M V R (succ H) N) B M R N H i hi).andI
        (residual_raised (rightMap M V R (succ H) N) B M R N H b Rc q i hi mKilled bKilled))
      (residual_annihilated M B V R N H i hi inverse))

/-- If `B · V` is the identity and the column-raising derivations kill the buffers of all rows of
`M` and of `B`, uniqueness in the class gives the per-row expansion statement: every row of `M` is a
combination of the rows of `B`. -/
theorem expansion_rows_of_uniqueness (M B V R N H b Rc q : PTm n)
    (inverse : Γ ⊢[PRAAx] identityCells (rightMap B V N (succ H) N) N)
    (mKilled : Γ ⊢[PRAAx] tableKilled M H b Rc q R) (bKilled : Γ ⊢[PRAAx] tableKilled B H b Rc q N)
    (unique : Γ ⊢[PRAAx] uniqueness H b Rc q M B R N V) :
    Γ ⊢[PRAAx] expansionRows M B R (succ H) N := by
  refine expansion_rows_of_agreement M B (rightMap M V R (succ H) N) R (succ H) N ?_
  unfold coefficientAgreement
  ipra_enter [hi] with [inverse, mKilled, bKilled, unique] using [subst_identityCells, subst_rightMap,
    subst_tableKilled, subst_uniqueness, subst_equalRow, ConciseIPRA.PTm.subst_succ]
  exact expansion_row_of_uniqueness _ _ _ _ _ _ _ _ _ (var 0) hi inverse mKilled bKilled unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiResidual
