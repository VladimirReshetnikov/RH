import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

/-!
# A polynomial minor depends only on the cells of its label matrix

`TerminalFillingPolynomialMinor.polynomialMinor E b m L` is the coefficient buffer of the
determinant of the `m × m` matrix of monomials whose exponents are `b ^ E[r][j]`. The label matrix
`E` enters only through its cells `E[r][j]` with `r, j < m`.

Statements, for arbitrary terms in an arbitrary context:

* `table_congr_cells`: two tables built by the same cell program from two data terms have the same
  code if the program gives equal cells at every position of the table;
* `polynomial_minor_congr`: if `E` and `E'` have equal cells below `m` (`cellsEqual E E' m`), then
  `polynomialMinor E b m L` and `polynomialMinor E' b m L` are the same code;
* `horizon_congr`: in that case the computed horizons `horizon E b m` and `horizon E' b m` are
  equal, and `computed_minor_congr` gives the equality of the minors at their computed horizons;
* `filling_polynomial_congr`: two fillings whose first `d` columns have equal heights and label
  matrices with equal cells (`columnsEqual F F' d`) have the same filling polynomial
  `fillingPolynomial F b d`, at every radix `b`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionMinorCongruence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (determinant subst_determinant)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table row subst_row rowBody tableBody row_body_at table_body_at)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open TerminalFillingPolynomialMinor
  (exponentAt subst_exponentAt polynomialMinor subst_polynomialMinor horizon subst_horizon)

open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

open private polynomialBody polynomialTable monomial rowHorizonBody rowHorizon horizonBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor
open private coefficients degree fold_zero fold_succ from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Tables with equal cells -/

/-- Two rows built by the same cell program from two data terms are the same code if the program
gives equal cells below the row length. The cell hypothesis is a derivation under the column
binder. -/
theorem row_congr_cells (f : PTm 3) (b x y r : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Syn.subst ![Syn.shift r, var 0, Syn.shift x] f ≐ Syn.subst ![Syn.shift r, var 0, Syn.shift y] f)) :
    Γ ⊢[PRAAx] row f b x r ≐ row f b y r := by
  refine sequence_congr_bounded (rowBody f) (rowBody f) b (pairT r x) (pairT r y) (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT]
  exact (row_body_at f _ _ (var 0)).eqTrans
    ((Prf.impE h.allOpen.wk Prf.hyp0).eqTrans (row_body_at f _ _ (var 0)).eqSymm)

/-- Two tables built by the same cell program from two data terms are the same code if their rows
are. The row hypothesis is a derivation under the row binder. -/
theorem table_congr_rows (f : PTm 3) (a b x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      row f (Syn.shift b) (Syn.shift x) (var 0) ≐ row f (Syn.shift b) (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] table f a b x ≐ table f a b y := by
  refine sequence_congr_bounded (tableBody f) (tableBody f) a (pairT b x) (pairT b y) (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT]
  exact (table_body_at f _ _ (var 0)).eqTrans
    ((Prf.impE h.allOpen.wk Prf.hyp0).eqTrans (table_body_at f _ _ (var 0)).eqSymm)

/-! ## Label matrices with equal cells -/

/-- Row `r` of `E` and of `E'` have equal cells in the first `m` columns. -/
def rowCellsEqual (E E' m r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift E) (Syn.shift r) (var 0) ≐ cell (Syn.shift E') (Syn.shift r) (var 0))

/-- `E` and `E'` have equal cells in the first `m` rows and columns. -/
def cellsEqual (E E' m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rowCellsEqual (Syn.shift E) (Syn.shift E') (Syn.shift m) (var 0))

ipra_subst rowCellsEqual [subst_up_shift', subst_lt, subst_cell]
ipra_subst cellsEqual [subst_up_shift', subst_lt, subst_rowCellsEqual]

theorem cells_equal_at (E E' m r j : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] cell E r j ≐ cell E' r j := by
  have rowEq : Γ ⊢[PRAAx] rowCellsEqual E E' m r := by ipra_elim h at r with [hr] using [cellsEqual]
  ipra_elim rowEq at j with [hj] using [rowCellsEqual]

theorem exponent_congr (E E' b m r j : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] exponentAt E b r j ≐ exponentAt E' b r j := by
  unfold exponentAt
  exact congrAp2 powF (cells_equal_at E E' m r j h hr hj) (.eqRefl b)

private theorem polynomial_body_at (E b L r j : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![r, j, pairT E (pairT b L)] polynomialBody ≐ monomial (exponentAt E b r j) L := by
  simp only [polynomialBody]
  have tail := snd_pair (Γ := Γ) E (pairT b L)
  ipra_congr (monomial (exponentAt (var 0) (var 1) (var 2) (var 3)) (var 4) : PTm 5)
    with [fst_pair E (pairT b L), tail.fstE, .eqRefl r, .eqRefl j, tail.sndE]

private theorem polynomial_cell_congr (E E' b m L r j : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] Syn.subst ![r, j, pairT E (pairT b L)] polynomialBody ≐
      Syn.subst ![r, j, pairT E' (pairT b L)] polynomialBody := by
  have monomials : Γ ⊢[PRAAx] monomial (exponentAt E b r j) L ≐ monomial (exponentAt E' b r j) L := by
    ipra_congr (monomial (var 0) (var 1) : PTm 2) with [exponent_congr E E' b m r j h hr hj, .eqRefl L]
  exact (polynomial_body_at E b L r j).eqTrans (monomials.eqTrans (polynomial_body_at E' b L r j).eqSymm)

private theorem polynomial_row_congr (E E' b m L r : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m)
    (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] row polynomialBody m (pairT E (pairT b L)) r ≐ row polynomialBody m (pairT E' (pairT b L)) r := by
  refine row_congr_cells _ _ _ _ _ ?_
  ipra_enter [hj] with [h, hr] using [subst_cellsEqual, subst_pairT]
  exact polynomial_cell_congr _ _ _ _ _ _ (var 0) h hr hj

/-- Label matrices with equal cells give the same matrix of monomials. -/
theorem polynomial_table_congr (E E' b m L : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m) :
    Γ ⊢[PRAAx] polynomialTable E b m L ≐ polynomialTable E' b m L := by
  unfold polynomialTable
  refine table_congr_rows _ _ _ _ _ ?_
  ipra_enter [hr] with [h] using [subst_cellsEqual, subst_pairT]
  exact polynomial_row_congr _ _ _ _ _ (var 0) h hr

/-- A polynomial minor depends only on the cells of its label matrix. -/
theorem polynomial_minor_congr (E E' b m L : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m) :
    Γ ⊢[PRAAx] polynomialMinor E b m L ≐ polynomialMinor E' b m L := by
  unfold polynomialMinor
  ipra_congr (determinant (var 0) (var 1) (var 2) : PTm 3)
    with [polynomial_table_congr E E' b m L h, .eqRefl m, .eqRefl L] using [subst_determinant]

/-! ## The computed horizon -/

private theorem row_horizon_body_at (E b r j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowHorizonBody j (pairT E (pairT b r)) ≐ exponentAt E b r j := by
  simp only [rowHorizonBody, inst2, subst_exponentAt, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) E (pairT b r)
  ipra_congr (exponentAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair E (pairT b r), tail.fstE, tail.sndE, .eqRefl j]

private theorem horizon_body_at (E b m r : PTm n) :
    Γ ⊢[PRAAx] inst2 horizonBody r (pairT E (pairT b m)) ≐ rowHorizon E b m r := by
  simp only [horizonBody, inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, rowHorizon, subst_ap2, subst_pairT]
  have tail := snd_pair (Γ := Γ) E (pairT b m)
  exact congrAp2 _ tail.sndE (congrPairT (fst_pair E (pairT b m)) (congrPairT tail.fstE (.eqRefl r)))

private theorem row_horizon_congr (E E' b m r : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] rowHorizon E b m r ≐ rowHorizon E' b m r := by
  unfold rowHorizon
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [h, hr] using [subst_cellsEqual, subst_pairT]
  exact (row_horizon_body_at _ _ _ (var 0)).eqTrans
    ((exponent_congr _ _ _ _ _ (var 0) h hr hj).eqTrans (row_horizon_body_at _ _ _ (var 0)).eqSymm)

/-- Label matrices with equal cells have the same computed horizon. -/
theorem horizon_congr (E E' b m : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m) :
    Γ ⊢[PRAAx] horizon E b m ≐ horizon E' b m := by
  unfold horizon
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hr] with [h] using [subst_cellsEqual, subst_pairT]
  exact (horizon_body_at _ _ _ (var 0)).eqTrans
    ((row_horizon_congr _ _ _ _ (var 0) h hr).eqTrans (horizon_body_at _ _ _ (var 0)).eqSymm)

/-- Label matrices with equal cells give the same minor at the computed horizon. -/
theorem computed_minor_congr (E E' b m : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m) :
    Γ ⊢[PRAAx] polynomialMinor E b m (horizon E b m) ≐ polynomialMinor E' b m (horizon E' b m) := by
  have fixed : Γ ⊢[PRAAx] polynomialMinor E' b m (horizon E b m) ≐ polynomialMinor E' b m (horizon E' b m) := by
    ipra_congr (polynomialMinor (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl E', .eqRefl b, .eqRefl m, horizon_congr E E' b m h] using [subst_polynomialMinor]
  exact (polynomial_minor_congr E E' b m (horizon E b m) h).eqTrans fixed

/-! ## The filling polynomial -/

/-- The first `d` columns of the fillings `F` and `F'` have equal heights and label matrices with
equal cells. -/
def columnsEqual (F F' d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶
    ((sndT (entry (Syn.shift F) (var 0)) ≐ sndT (entry (Syn.shift F') (var 0))) ⋏
      cellsEqual (fstT (entry (Syn.shift F) (var 0))) (fstT (entry (Syn.shift F') (var 0)))
        (sndT (entry (Syn.shift F) (var 0)))))

ipra_subst columnsEqual [subst_up_shift', subst_lt, subst_entry, subst_cellsEqual]

theorem columns_equal_at (F F' d j : PTm n) (h : Γ ⊢[PRAAx] columnsEqual F F' d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] (sndT (entry F j) ≐ sndT (entry F' j)) ⋏
      cellsEqual (fstT (entry F j)) (fstT (entry F' j)) (sndT (entry F j)) := by
  ipra_elim h at j with [hj] using [columnsEqual]

private theorem column_congr (c c' b : PTm n) (hh : Γ ⊢[PRAAx] sndT c ≐ sndT c')
    (hc : Γ ⊢[PRAAx] cellsEqual (fstT c) (fstT c') (sndT c)) :
    Γ ⊢[PRAAx] (coefficients c b ≐ coefficients c' b) ⋏ (degree c b ≐ degree c' b) := by
  have minors : Γ ⊢[PRAAx] polynomialMinor (fstT c') b (sndT c) (horizon (fstT c') b (sndT c)) ≐
      polynomialMinor (fstT c') b (sndT c') (horizon (fstT c') b (sndT c')) := by
    ipra_congr (polynomialMinor (var 0) (var 1) (var 2) (horizon (var 0) (var 1) (var 2)) : PTm 3)
      with [.eqRefl (fstT c'), .eqRefl b, hh] using [subst_polynomialMinor, subst_horizon]
  have horizons : Γ ⊢[PRAAx] horizon (fstT c') b (sndT c) ≐ horizon (fstT c') b (sndT c') := by
    ipra_congr (horizon (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (fstT c'), .eqRefl b, hh]
      using [subst_horizon]
  exact .andI ((computed_minor_congr (fstT c) (fstT c') b (sndT c) hc).eqTrans minors)
    (congrMul hh ((horizon_congr (fstT c) (fstT c') b (sndT c) hc).eqTrans horizons))

private theorem filling_step_congr (F F' b d : PTm n) (h : Γ ⊢[PRAAx] columnsEqual F F' (succ d))
    (ih : Γ ⊢[PRAAx] fillingPolynomial F b d ≐ fillingPolynomial F' b d) :
    Γ ⊢[PRAAx] fillingPolynomial F b (succ d) ≐ fillingPolynomial F' b (succ d) := by
  have col := columns_equal_at F F' (succ d) d h (Order.lt_succ_of_le (le_refl d))
  have parts := column_congr (entry F d) (entry F' d) b col.andE₁ col.andE₂
  exact (fold_succ F b d).eqTrans
    ((GaussianPolynomialDeterminantTerms.product_congr ih parts.andE₁ (congrPred (congrFst ih)) parts.andE₂).eqTrans
      (fold_succ F' b d).eqSymm)

/-- Columns that are equal up to `d` are equal up to every smaller bound. -/
theorem columns_equal_mono (F F' d k : PTm n) (h : Γ ⊢[PRAAx] columnsEqual F F' d) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] columnsEqual F F' k := by
  unfold columnsEqual
  ipra_enter [hj] with [h, hk] using [subst_columnsEqual]
  exact columns_equal_at _ _ _ (var 0) h (lt_of_lt_of_le hj hk)

/-- Two fillings whose first `d` columns have equal heights and label matrices with equal cells
have the same filling polynomial. -/
theorem filling_polynomial_congr (F F' b d : PTm n) (h : Γ ⊢[PRAAx] columnsEqual F F' d) :
    Γ ⊢[PRAAx] fillingPolynomial F b d ≐ fillingPolynomial F' b d := by
  ipra_qfind_upto d with (fillingPolynomial (Syn.shift F) (Syn.shift b) (var 0) ≐
    fillingPolynomial (Syn.shift F') (Syn.shift b) (var 0)) (trivial) [subst_fillingPolynomial]
  · exact (fold_zero F b).eqTrans (fold_zero F' b).eqSymm
  · ipra_step [ih, hlt] with [h] using [subst_columnsEqual, subst_fillingPolynomial]
    exact filling_step_congr _ _ _ (var 0) (columns_equal_mono _ _ _ _ h hlt) ih

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionMinorCongruence
