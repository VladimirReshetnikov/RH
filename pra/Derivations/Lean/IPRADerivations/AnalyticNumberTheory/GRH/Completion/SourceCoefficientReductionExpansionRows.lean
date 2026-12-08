import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotIdentity
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-!
# The expansion identity reduced to one increasing-filling row at a time

Notation. For a diagram `D` with a marking `P` of `N = count` rows and a list `Pv` of pivot columns,
let `H = markedHorizon D P d count`, `L = H + 1`, `R = retainedFillingCount D d`,

* `M = increasingTable D P d count`, the `R × L` table whose cell `(i, e)` is the coefficient of
  degree `e` of the polynomial of the `i`-th increasing filling of `D`;
* `B = markedTable D P d count`, the `N × L` table whose cell `(t, e)` is the coefficient of degree
  `e` of the polynomial of the marked row `t`;
* `Û = integerTable (markedInverse D P d count Pv) L N`, the `L × N` table of the triangular right
  inverse of `B` on the pivot columns.

What `expansionIdentity D P d count Pv` says, cell by cell: for every `i < R` and every `e < L`,

    recode (Σ_{s < N} (Σ_{c < L} M[i][c] · Û[c][s]) · B[s][e]) = recode M[i][e],

where `recode` is the canonical form of a Gaussian rational code. In words: the row `i` of `M` is
the combination of the rows of `B` whose coefficient at `s` is the cell `(i, s)` of `M · Û`.

The per-row statement. `rowExpansion M B R L N i` is the formula

    ∃ A, ∀ e < L, recode (Σ_{s < N} A[i][s] · B[s][e]) = recode M[i][e]:

the row `i` of `M` is some combination of the rows of `B`, with Gaussian rational coefficients
stored in the row `i` of a table `A`. Nothing is asked of the coefficients: no integrality, no
bound, and they need not be the cells of `M · Û`. `expansionRows M B R L N` is `rowExpansion` at
every `i < R`.

Proved, for arbitrary terms in an arbitrary context:

* `expansion_row_of_coefficients`, `expansion_row_of_exists`: if `B · Û` is the identity
  (`identityCells`), a row of `M` that is a combination of the rows of `B` is the combination with
  the coefficients read from `M · Û`. The proof computes `(A · B) · Û = A · (B · Û) = A` on the
  row.
* `expansion_agreement_of_rows`: hence `expansionRows M B R L N` gives `(M · Û) · B = M`.
* `expansion_rows_of_agreement`: conversely any coefficient table `A` with `A · B = M` gives
  `expansionRows`; with `A = M · Û` this is the expansion identity itself. So under the pivot
  identity the expansion identity and `expansionRows` are equivalent.
* `expansion_identity_of_rows`: for a diagram and a marking, the pivot identity and
  `expansionRows` of the two coefficient tables give `expansionIdentity`.
* `search_result_of_row_expansions`: for the raw-order marking of the computed family, under the
  validity predicate of the source inputs, `expansionRows` gives the original search result. The
  pivot identity is `SourceCoefficientReductionPivotIdentity.raw_pivot_identity`.
* `row_expansion_of_member`: a row of `M` that agrees with the row `t < N` of `B` satisfies
  `rowExpansion`, with the unit coefficients `delta t s`.

`expansionRows` for the computed family is the hypothesis of `search_result_of_row_expansions`. It
is not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionRows

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta subst_delta table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarBody scalarData subst_scalarData scalar_body_at scalarDot)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank
  (identityCells subst_identityCells identityRow subst_identityRow)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionCertificate
  (pivotIdentity pivot_triangular_of_identity increasingTable expansionIdentity)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon markedTable markedInverse marked_right_inverse)
open SourceCoefficientReductionPivotIdentity (pivotColumns raw_pivot_identity search_result_of_expansion)
open SourceCoefficientReductionSearch (searchResult)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalIntegralCoefficientCertificate (integerTable)
open TerminalSourceFamilyTable (profile familyAt)
open TerminalSourceRawFibreMarking (rawFibreMarking)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow subst_equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Readers -/

/-- Read one cell of a row agreement. -/
theorem equal_row_at (A B L i j : PTm n) (h : Γ ⊢[PRAAx] equalRow A B L i) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ recode (cell B i j) := by
  ipra_elim h at j with [hj] using [equalRow]

/-- Read one row of a table agreement. -/
theorem agreement_row_at (A B N L i : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B N L)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] equalRow A B L i := by
  ipra_elim h at i with [hi] using [coefficientAgreement, subst_equalRow]

/-- Read one cell of an identity table. -/
theorem identity_cell_at (T N i j : PTm n) (h : Γ ⊢[PRAAx] identityCells T N) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] recode (cell T i j) ≐ delta i j := by
  have row : Γ ⊢[PRAAx] identityRow T N i := by ipra_elim h at i with [hi] using [identityCells]
  ipra_elim row at j with [hj] using [identityRow]

/-! ## Two rows with the same canonical cells have the same products -/

private theorem equal_row_term (Y M U L i s c : PTm n) (h : Γ ⊢[PRAAx] equalRow Y M L i)
    (hc : Γ ⊢[PRAAx] lt c L) :
    Γ ⊢[PRAAx] inst2 scalarBody c (scalarData Y U i s) ≐ inst2 scalarBody c (scalarData M U i s) :=
  (scalar_body_at Y U i s c).eqTrans
    ((qmul_recode_left _ _).eqSymm.eqTrans
      ((qmul_congr (equal_row_at Y M L i c h hc) (.eqRefl _)).eqTrans
        ((qmul_recode_left _ _).eqTrans (scalar_body_at M U i s c).eqSymm)))

/-- Rows with the same canonical cells have the same product with every column. -/
theorem dot_of_equal_row (Y M U L i s : PTm n) (h : Γ ⊢[PRAAx] equalRow Y M L i) :
    Γ ⊢[PRAAx] scalarDot Y U L i s ≐ scalarDot M U L i s := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody scalarBody L
      (scalarData Y U i s) (scalarData M U i s) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hc] with [h] using [subst_equalRow, subst_scalarData]
    exact equal_row_term _ _ _ _ _ _ (var 0) h hc
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms

/-! ## Multiplication by an identity table on the right -/

private theorem swap_delta (r j : PTm n) : Γ ⊢[PRAAx] delta r j ≐ delta j r := by
  refine .orE (eq_or_ne r j) ?_ ?_
  · exact (delta_equal _ _ Prf.hyp0).eqTrans (delta_equal _ _ Prf.hyp0.eqSymm).eqSymm
  · have reverse : neg (r ≐ j) :: Γ ⊢[PRAAx] neg (j ≐ r) := .impI (.impE Prf.hyp1 Prf.hyp0.eqSymm)
    exact (delta_unequal _ _ Prf.hyp0).eqTrans (delta_unequal _ _ reverse).eqSymm

private def rowReader : PTm 2 := entry (var 1) (var 0)

private theorem row_reader_at (F i j : PTm n) : inst2 rowReader j (entry F i) = cell F i j := by
  simp only [rowReader, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, cell]

private theorem identity_term (F I N i j k : PTm n) (h : Γ ⊢[PRAAx] identityCells I N)
    (hk : Γ ⊢[PRAAx] lt k N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 scalarBody k (scalarData F I i j) ≐ inst2 (GaussianRationalMatrixFiniteSums.deltaBody rowReader) k (pairT j (entry F i)) := by
  have d := GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) rowReader j k (entry F i)
  rw [row_reader_at] at d
  exact (scalar_body_at F I i j k).eqTrans
    ((qmul_recode_right _ _).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) ((identity_cell_at I N k j h hk hj).eqTrans (swap_delta k j))).eqTrans
        ((qmul_commutative _ _).eqTrans d.eqSymm)))

/-- The product of a row with a column of an identity table is the canonical form of the cell of
the row at that column. -/
theorem dot_identity_right (F I N i j : PTm n) (h : Γ ⊢[PRAAx] identityCells I N)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] scalarDot F I N i j ≐ recode (cell F i j) := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody (GaussianRationalMatrixFiniteSums.deltaBody rowReader) N
      (scalarData F I i j) (pairT j (entry F i)) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hk] with [h, hj] using [subst_identityCells, subst_scalarData, subst_pairT, subst_entry]
    exact identity_term _ _ _ _ _ (var 0) h hk hj
  have selected : Γ ⊢[PRAAx] scalarDot F I N i j ≐ GaussianRationalMatrixFiniteSums.deltaSum rowReader N j (entry F i) :=
    GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms
  have value := GaussianRationalMatrixFiniteSums.sum_delta (Γ := Γ) rowReader N j (entry F i) hj
  rw [row_reader_at] at value
  exact selected.eqTrans value

/-! ## One row -/

variable (M B U A R L N : PTm n)

/-- The coordinates of a combination of the rows of `B`, read through a right inverse of `B`, are
the canonical forms of its coefficients. -/
theorem coordinate_at (i s : PTm n) (inverse : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N)
    (hi : Γ ⊢[PRAAx] lt i R) (row : Γ ⊢[PRAAx] equalRow (rightMap A B R N L) M L i)
    (hs : Γ ⊢[PRAAx] lt s N) : Γ ⊢[PRAAx] cell (rightMap M U R L N) i s ≐ recode (cell A i s) :=
  (right_map_cell M U R L N i s hi hs).eqTrans
    ((dot_of_equal_row (rightMap A B R N L) M U L i s row).eqSymm.eqTrans
      ((right_map_cell (rightMap A B R N L) U R L N i s hi hs).eqSymm.eqTrans
        ((right_map_assoc_at A B U R N L N i s hi hs).eqTrans
          ((right_map_cell A (rightMap B U N L N) R N N i s hi hs).eqTrans
            (dot_identity_right A (rightMap B U N L N) N i s inverse hs)))))

private theorem product_term (i j s : PTm n) (inverse : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N)
    (hi : Γ ⊢[PRAAx] lt i R) (row : Γ ⊢[PRAAx] equalRow (rightMap A B R N L) M L i)
    (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] inst2 scalarBody s (scalarData (rightMap M U R L N) B i j) ≐
      inst2 scalarBody s (scalarData A B i j) :=
  (scalar_body_at _ B i j s).eqTrans
    ((qmul_congr (coordinate_at M B U A R L N i s inverse hi row hs) (.eqRefl _)).eqTrans
      ((qmul_recode_left _ _).eqTrans (scalar_body_at A B i j s).eqSymm))

/-- One cell of the expansion identity from a combination of the rows of `B`. -/
theorem expansion_cell_of_coefficients (i j : PTm n)
    (inverse : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N) (hi : Γ ⊢[PRAAx] lt i R)
    (row : Γ ⊢[PRAAx] equalRow (rightMap A B R N L) M L i) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] recode (cell (rightMap (rightMap M U R L N) B R N L) i j) ≐ recode (cell M i j) := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody scalarBody N
      (scalarData (rightMap M U R L N) B i j) (scalarData A B i j) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hs] with [inverse, hi, row] using [subst_identityCells, subst_rightMap, subst_equalRow,
      subst_scalarData]
    exact product_term _ _ _ _ _ _ _ _ _ (var 0) inverse hi row hs
  have same : Γ ⊢[PRAAx] cell (rightMap (rightMap M U R L N) B R N L) i j ≐ cell (rightMap A B R N L) i j :=
    (right_map_cell _ B R N L i j hi hj).eqTrans
      ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
        (right_map_cell A B R N L i j hi hj).eqSymm)
  exact (recode_congr same).eqTrans (equal_row_at _ _ _ _ j row hj)

/-- If `B · U` is the identity and the row `i` of `M` is the combination of the rows of `B` with
the coefficients in the row `i` of `A`, then the row `i` of `M` is the combination of the rows of
`B` with the coefficients in the row `i` of `M · U`. -/
theorem expansion_row_of_coefficients (i : PTm n)
    (inverse : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N) (hi : Γ ⊢[PRAAx] lt i R)
    (row : Γ ⊢[PRAAx] equalRow (rightMap A B R N L) M L i) :
    Γ ⊢[PRAAx] equalRow (rightMap (rightMap M U R L N) B R N L) M L i := by
  unfold equalRow
  ipra_enter [hj] with [inverse, hi, row] using [subst_identityCells, subst_rightMap, subst_equalRow]
  exact expansion_cell_of_coefficients _ _ _ _ _ _ _ _ (var 0) inverse hi row hj

/-! ## The per-row statement -/

/-- The row `i` of `M` is a combination of the first `N` rows of `B` on the first `L` columns, with
Gaussian rational coefficients stored in the row `i` of some table. -/
def rowExpansion (i : PTm n) : Fm PTm n :=
  .ex (equalRow (rightMap (var 0) (Syn.shift B) (Syn.shift R) (Syn.shift N) (Syn.shift L)) (Syn.shift M)
    (Syn.shift L) (Syn.shift i))

/-- Every one of the first `R` rows of `M` satisfies `rowExpansion`. -/
def expansionRows : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶
    rowExpansion (Syn.shift M) (Syn.shift B) (Syn.shift R) (Syn.shift L) (Syn.shift N) (var 0))

ipra_subst rowExpansion [subst_up_shift', subst_equalRow, subst_rightMap]
ipra_subst expansionRows [subst_up_shift', subst_lt, subst_rowExpansion]

/-- Read the per-row statement at a row. -/
theorem expansion_rows_at (i : PTm n) (rows : Γ ⊢[PRAAx] expansionRows M B R L N)
    (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx] rowExpansion M B R L N i := by
  ipra_elim rows at i with [hi] using [expansionRows, subst_rowExpansion]

/-- A coefficient table whose row `i` combines the rows of `B` to the row `i` of `M` is a witness
of `rowExpansion`. -/
theorem row_expansion_of_coefficients (i : PTm n)
    (row : Γ ⊢[PRAAx] equalRow (rightMap A B R N L) M L i) : Γ ⊢[PRAAx] rowExpansion M B R L N i := by
  unfold rowExpansion
  refine .exI A ?_
  simpa only [subst_equalRow, subst_rightMap, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using row

/-- If `B · U` is the identity, a row of `M` that is some combination of the rows of `B` is the
combination with the coefficients in the same row of `M · U`. -/
theorem expansion_row_of_exists (i : PTm n)
    (inverse : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N) (hi : Γ ⊢[PRAAx] lt i R)
    (row : Γ ⊢[PRAAx] rowExpansion M B R L N i) :
    Γ ⊢[PRAAx] equalRow (rightMap (rightMap M U R L N) B R N L) M L i := by
  unfold rowExpansion at row
  refine Prf.exE row ?_
  let φ := equalRow (rightMap (var 0) (Syn.shift B) (Syn.shift R) (Syn.shift N) (Syn.shift L)) (Syn.shift M)
    (Syn.shift L) (Syn.shift i)
  have inverse' : φ :: Γ.map Fm.shift ⊢[PRAAx]
      identityCells (rightMap (Syn.shift B) (Syn.shift U) (Syn.shift N) (Syn.shift L) (Syn.shift N))
        (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using inverse.shift.wk
  have hi' : φ :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift i) (Syn.shift R) := (Order.shift_lt hi).wk
  have step := expansion_row_of_coefficients (Syn.shift M) (Syn.shift B) (Syn.shift U) (var 0) (Syn.shift R)
    (Syn.shift L) (Syn.shift N) (Syn.shift i) inverse' hi' (Prf.hyp0 : φ :: Γ.map Fm.shift ⊢[PRAAx] φ)
  simpa only [φ, Fm.shift, Syn.shift, subst_equalRow, subst_rightMap] using step

/-! ## The tables -/

/-- If `B · U` is the identity and every row of `M` is a combination of the rows of `B`, then
`(M · U) · B = M` cell by cell. -/
theorem expansion_agreement_of_rows (inverse : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N)
    (rows : Γ ⊢[PRAAx] expansionRows M B R L N) :
    Γ ⊢[PRAAx] coefficientAgreement (rightMap (rightMap M U R L N) B R N L) M R L := by
  unfold coefficientAgreement
  ipra_enter [hi] with [inverse, rows] using [subst_identityCells, subst_rightMap, subst_expansionRows,
    subst_equalRow]
  exact expansion_row_of_exists _ _ _ _ _ _ (var 0) inverse hi (expansion_rows_at _ _ _ _ _ (var 0) rows hi)

/-- A coefficient table `A` with `A · B = M` cell by cell gives the per-row statement. -/
theorem expansion_rows_of_agreement (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap A B R N L) M R L) :
    Γ ⊢[PRAAx] expansionRows M B R L N := by
  unfold expansionRows
  ipra_enter [hi] with [h] using [subst_coefficientAgreement, subst_rightMap, subst_rowExpansion]
  exact row_expansion_of_coefficients _ _ _ _ _ _ (var 0) (agreement_row_at _ _ _ _ (var 0) h hi)

/-! ## A row of `M` that is a row of `B` -/

private def unitBody : PTm 3 := delta (var 2) (var 1)

/-- The table with `R` rows and `N` columns all of whose rows are the unit vector of `t`. -/
def unitRows (t : PTm n) : PTm n := table unitBody R N t

private theorem unit_rows_at (t i s : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] cell (unitRows R N t) i s ≐ delta t s := by
  simpa only [unitRows, unitBody, subst_delta, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using table_lookup unitBody R N t i s hi hs

private def columnReader : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem column_reader_at (j s : PTm n) :
    Γ ⊢[PRAAx] inst2 columnReader s (pairT B j) ≐ cell B s j := by
  simp only [columnReader, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [fst_pair B j, .eqRefl s, snd_pair B j]
    using [subst_cell]

private theorem unit_term (t i j s : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] inst2 scalarBody s (scalarData (unitRows R N t) B i j) ≐
      inst2 (GaussianRationalMatrixFiniteSums.deltaBody columnReader) s (pairT t (pairT B j)) :=
  (scalar_body_at _ B i j s).eqTrans
    ((qmul_congr (unit_rows_at R N t i s hi hs) (column_reader_at B j s).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at columnReader t s (pairT B j)).eqSymm)

/-- The combination of the rows of `B` with the unit coefficients of `t` is the row `t` of `B`. -/
theorem unit_rows_product (t i j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i R)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] cell (rightMap (unitRows R N t) B R N L) i j ≐ recode (cell B t j) := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody (GaussianRationalMatrixFiniteSums.deltaBody columnReader) N
      (scalarData (unitRows R N t) B i j) (pairT t (pairT B j)) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hs] with [hi] using [subst_scalarData, subst_pairT, unitRows, subst_table]
    exact unit_term _ _ _ _ _ _ (var 0) hi hs
  have selected : Γ ⊢[PRAAx] scalarDot (unitRows R N t) B N i j ≐ GaussianRationalMatrixFiniteSums.deltaSum columnReader N t (pairT B j) :=
    GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms
  exact (right_map_cell _ B R N L i j hi hj).eqTrans
    (selected.eqTrans ((GaussianRationalMatrixFiniteSums.sum_delta columnReader N t (pairT B j) ht).eqTrans (recode_congr (column_reader_at B j t))))

private theorem member_cell (t i j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i R)
    (hj : Γ ⊢[PRAAx] lt j L) (same : Γ ⊢[PRAAx] recode (cell M i j) ≐ recode (cell B t j)) :
    Γ ⊢[PRAAx] recode (cell (rightMap (unitRows R N t) B R N L) i j) ≐ recode (cell M i j) :=
  (recode_congr (unit_rows_product B R L N t i j ht hi hj)).eqTrans
    ((GaussianTranslatedNonconstant.recode_eq _ (GaussianTranslatedNonconstant.recode_canonical _)).eqTrans
      same.eqSymm)

/-- The canonical cells of the row `i` of `M` are those of the row `t` of `B`. -/
def sameRow (i t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    recode (cell (Syn.shift M) (Syn.shift i) (var 0)) ≐ recode (cell (Syn.shift B) (Syn.shift t) (var 0)))

ipra_subst sameRow [subst_up_shift', subst_lt, subst_recode, subst_cell]

/-- Read one cell of `sameRow`. -/
theorem same_row_at (i t j : PTm n) (same : Γ ⊢[PRAAx] sameRow M B L i t) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] recode (cell M i j) ≐ recode (cell B t j) := by
  ipra_elim same at j with [hj] using [sameRow]

/-- A row of `M` that agrees with the row `t < N` of `B` is a combination of the rows of `B`: the
coefficients are the unit vector of `t`. -/
theorem row_expansion_of_member (t i : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i R)
    (same : Γ ⊢[PRAAx] sameRow M B L i t) : Γ ⊢[PRAAx] rowExpansion M B R L N i := by
  refine row_expansion_of_coefficients M B (unitRows R N t) R L N i ?_
  unfold equalRow
  ipra_enter [hj] with [ht, hi, same] using [subst_sameRow, subst_rightMap, unitRows, subst_table]
  exact member_cell _ _ _ _ _ _ _ (var 0) ht hi hj (same_row_at _ _ _ _ _ (var 0) same hj)

/-! ## The diagram -/

variable (D P d count Pv : PTm n)

/-- The pivot identity and the per-row statement for the two coefficient tables of a diagram give
the expansion identity. -/
theorem expansion_identity_of_rows
    (hp : Γ ⊢[PRAAx] pivotIdentity (markedTable D P d count) Pv count (succ (markedHorizon D P d count)))
    (rows : Γ ⊢[PRAAx] expansionRows (increasingTable D P d count) (markedTable D P d count)
      (retainedFillingCount D d) (succ (markedHorizon D P d count)) count) :
    Γ ⊢[PRAAx] expansionIdentity D P d count Pv :=
  expansion_agreement_of_rows (increasingTable D P d count) (markedTable D P d count)
    (integerTable (markedInverse D P d count Pv) (succ (markedHorizon D P d count)) count)
    (retainedFillingCount D d) (succ (markedHorizon D P d count)) count
    (marked_right_inverse D P d count Pv
      (pivot_triangular_of_identity _ (diagramRadix D d) d count (markedHorizon D P d count) Pv hp)).andE₂ rows

/-- The expansion identity gives the per-row statement: the coefficients are the cells of
`M · U`. -/
theorem rows_of_expansion_identity (he : Γ ⊢[PRAAx] expansionIdentity D P d count Pv) :
    Γ ⊢[PRAAx] expansionRows (increasingTable D P d count) (markedTable D P d count)
      (retainedFillingCount D d) (succ (markedHorizon D P d count)) count :=
  expansion_rows_of_agreement (increasingTable D P d count) (markedTable D P d count)
    (rightMap (increasingTable D P d count)
      (integerTable (markedInverse D P d count Pv) (succ (markedHorizon D P d count)) count)
      (retainedFillingCount D d) (succ (markedHorizon D P d count)) count)
    (retainedFillingCount D d) (succ (markedHorizon D P d count)) count he

/-- For the raw-order marking of the computed family, under the validity predicate of the source
inputs: if every increasing-filling row of the diagram is a combination, with Gaussian rational
coefficients, of the rows of the family on the columns up to the marked horizon, the original
marking search succeeds. The per-row statement is the only hypothesis besides validity. -/
theorem search_result_of_row_expansions (D U S r c q : PTm n)
    (valid : Γ ⊢[PRAAx] sourceInputsValid D U S r c q)
    (rows : Γ ⊢[PRAAx] expansionRows
      (increasingTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (markedTable D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c)))
      (retainedFillingCount D (columnCount (profile S r c)))
      (succ (markedHorizon D (rawFibreMarking D U (familyAt S q c) (columnCount (profile S r c)))
        (columnCount (profile S r c)) (length (familyAt S q c))))
      (length (familyAt S q c))) :
    Γ ⊢[PRAAx] searchResult D (columnCount (profile S r c)) :=
  search_result_of_expansion D U S r c q valid
    (expansion_identity_of_rows D _ (columnCount (profile S r c)) (length (familyAt S q c))
      (pivotColumns S (diagramRadix D (columnCount (profile S r c))) q c) (raw_pivot_identity D U S r c q valid)
      rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionRows
