import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiRowBuffer
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-!
# A finite sum of derivations kills every combination of rows that it kills

Let `B` be a coefficient table with `N` rows and the columns `0, …, H`, and let `A` be a table of
Gaussian rational coefficients. The row `i` of `rightMap A B R N (H + 1)` is the combination
`Σ_{s < N} A[i][s] · B[s]` of the rows of `B`.

For a family of derivations of `SourceCoefficientReductionSemiDerivation`:

* `span_coefficient`: the coefficient of every degree `x` of the buffer of the row `i < R` of the
  combination is `Σ_{s < N} A[i][s] · B_s[x]`, where `B_s[x]` is the coefficient of the buffer of the
  row `s` of `B`;
* `rowsKilled cB lB dB B H b y K N` says that the derivation kills the buffer of every row `s < N`
  of `B`;
* `span_killed`: under `rowsKilled`, the derivation kills the buffer of the row `i < R` of the
  combination.

This is the closure of condition (R) of the class of `SourceCoefficientReductionSemiEuler` under
Gaussian rational combinations of any number of rows. The statements are for arbitrary terms in an
arbitrary context and arbitrary programs `cB`, `lB`, `dB`.

The proof writes the coefficient of the derivation applied to the combination as a double sum over
the rows `a < K` of the family and the rows `s < N` of `B`, exchanges the two sums
(`GaussianRationalFubini.fubini`) and takes the coefficient `A[i][s]` out of the sum over `a`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiSpan

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms scalarBody scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_cell)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open SourceCoefficientReductionSemiColumn (rowVanishes)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData raisingBody raising_body_at raisingSum derivedRow derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (digitScalar eulerCoefficient)
open SourceCoefficientReductionSemiRowBuffer (rowBuffer row_buffer_inside row_buffer_outside killed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The coefficients of a combination of rows -/

/-- The summand of the row `s`: the coefficient `A[i][s]` times the coefficient of degree `x` of the
row `s` of `B`. -/
def spanTerm (A B i H x s : PTm n) : PTm n :=
  qmul (cell A i s) (exponentCoefficient (rowBuffer B s H) H x)

ipra_subst spanTerm

theorem span_term_congr {A A' B B' i i' H H' x x' s s' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A')
    (hB : Γ ⊢[PRAAx] B ≐ B') (hi : Γ ⊢[PRAAx] i ≐ i') (hH : Γ ⊢[PRAAx] H ≐ H') (hx : Γ ⊢[PRAAx] x ≐ x')
    (hs : Γ ⊢[PRAAx] s ≐ s') : Γ ⊢[PRAAx] spanTerm A B i H x s ≐ spanTerm A' B' i' H' x' s' := by
  ipra_congr (spanTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hA, hB, hi, hH, hx, hs]

/-- The data of the sum over the rows of `B`. -/
def spanData (A B i H x : PTm n) : PTm n := pairT A (pairT B (pairT i (pairT H x)))

ipra_subst spanData

/-- The summand program of the sum over the rows of `B`. -/
def spanBody : PTm 2 :=
  spanTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

theorem span_body_at (A B i H x s : PTm n) :
    Γ ⊢[PRAAx] inst2 spanBody s (spanData A B i H x) ≐ spanTerm A B i H x s := by
  simp [spanBody, spanData, inst2]
  have t1 := snd_pair (Γ := Γ) A (pairT B (pairT i (pairT H x)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  exact span_term_congr (fst_pair A (pairT B (pairT i (pairT H x)))) t1.fstE t2.fstE t3.fstE t3.sndE (.eqRefl s)

/-- The coefficient of every degree `x` of the buffer of the row `i < R` of the combination
`rightMap A B R N (H + 1)` is the sum over the rows `s < N` of `B` of `A[i][s]` times the coefficient
of the buffer of the row `s`. -/
theorem span_coefficient (A B R N H i x : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer (rightMap A B R N (succ H)) i H) H x ≐
      GaussianRationalFiniteSum.sum spanBody N (spanData A B i H x) := by
  refine .orE (lt_or_le H x) ?_ ?_
  · refine (row_buffer_outside _ i H x Prf.hyp0).eqTrans (sum_zero_of_terms spanBody N (spanData A B i H x) ?_).eqSymm
    unfold zeroTerms
    ipra_enter [hs] with [hx := (Prf.hyp0 : lt H x :: Γ ⊢[PRAAx] lt H x)]
    exact (span_body_at _ _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (row_buffer_outside _ (var 0) _ _ hx)).eqTrans (qmul_zero_right _))
  · refine (row_buffer_inside _ i H x Prf.hyp0).eqTrans
      ((right_map_cell A B R N (succ H) i x hi.wk (Order.lt_succ_of_le Prf.hyp0)).eqTrans
        (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_))
    unfold termsEqual
    ipra_enter [hs] with [hx := (Prf.hyp0 : le x H :: Γ ⊢[PRAAx] le x H)]
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (row_buffer_inside _ (var 0) _ _ hx).eqSymm).eqTrans
        (span_body_at _ _ _ _ _ (var 0)).eqSymm)

/-! ## The cells of the double sum -/

variable (cB lB dB : PTm 2)

/-- The contribution of the row `a` of the family and the row `s` of `B` to the coefficient of
degree `d` of the derivation applied to the combination. -/
def spanCell (A B i H b y d a s : PTm n) : PTm n :=
  qmul (inst2 cB a y)
    (qmul (digitScalar b (inst2 lB a y) (d + inst2 dB a y)) (spanTerm A B i H (d + inst2 dB a y) s))

ipra_subst spanCell

theorem span_cell_congr {A A' B B' i i' H H' b b' y y' d d' a a' s s' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') (hi : Γ ⊢[PRAAx] i ≐ i') (hH : Γ ⊢[PRAAx] H ≐ H')
    (hb : Γ ⊢[PRAAx] b ≐ b') (hy : Γ ⊢[PRAAx] y ≐ y') (hd : Γ ⊢[PRAAx] d ≐ d') (ha : Γ ⊢[PRAAx] a ≐ a')
    (hs : Γ ⊢[PRAAx] s ≐ s') :
    Γ ⊢[PRAAx] spanCell cB lB dB A B i H b y d a s ≐ spanCell cB lB dB A' B' i' H' b' y' d' a' s' := by
  ipra_congr (spanCell cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [hA, hB, hi, hH, hb, hy, hd, ha, hs]

/-- The data of the cells. -/
def cellData (A B i H b y d : PTm n) : PTm n :=
  pairT A (pairT B (pairT i (pairT H (pairT b (pairT y d)))))

ipra_subst cellData

/-- The seven components of the data of the cells. -/
def fields (x : PTm n) : Fin 7 → PTm n := pairVectorField 6 x

@[simp] theorem subst_fields {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) (j : Fin 7) :
    Syn.subst σ (fields x j) = fields (Syn.subst σ x) j :=
  subst_pairVectorField σ 6 x j

theorem field_at (A B i H b y d : PTm n) (j : Fin 7) :
    Γ ⊢[PRAAx] fields (cellData A B i H b y d) j ≐ ![A, B, i, H, b, y, d] j :=
  pairVectorField_eq 6 ![A, B, i, H, b, y, d] (.eqRefl _) j

/-- The cell program: the row index is the row `a` of the family, the column index is the row `s`
of `B`. -/
def spanCellBody : PTm 3 :=
  spanCell cB lB dB (fields (var 2) 0) (fields (var 2) 1) (fields (var 2) 2) (fields (var 2) 3)
    (fields (var 2) 4) (fields (var 2) 5) (fields (var 2) 6) (var 0) (var 1)

theorem span_cell_at (A B i H b y d a s : PTm n) :
    Γ ⊢[PRAAx] inst3 (spanCellBody cB lB dB) a s (cellData A B i H b y d) ≐
      spanCell cB lB dB A B i H b y d a s := by
  simp [spanCellBody, inst3]
  exact span_cell_congr cB lB dB (field_at A B i H b y d 0) (field_at A B i H b y d 1)
    (field_at A B i H b y d 2) (field_at A B i H b y d 3) (field_at A B i H b y d 4)
    (field_at A B i H b y d 5) (field_at A B i H b y d 6) (.eqRefl a) (.eqRefl s)

/-! ## The rows of the double sum -/

/-- The summand of the row `a` of the derivation applied to the combination is the row `a` of the
double sum. -/
theorem raising_term_row (A B R N H b y d i a : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] raisingTerm cB lB dB (rowBuffer (rightMap A B R N (succ H)) i H) H b y d a ≐
      GaussianRationalFubini.row (spanCellBody cB lB dB) a N (cellData A B i H b y d) := by
  refine (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (span_coefficient A B R N H i _ hi))).eqTrans ?_
  refine ((qmul_congr (.eqRefl _)
      (GaussianRationalFiniteSum.sum_multiply spanBody _ N (spanData A B i H (d + inst2 dB a y))).eqSymm).eqTrans
    (GaussianRationalFiniteSum.sum_multiply (multiplyBody spanBody) _ N _).eqSymm).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold termsEqual
  ipra_enter [hs]
  rw [← GaussianRationalFubini.row_body_at]
  exact (multiply_body_at (multiplyBody spanBody) _ (var 0) _).eqTrans
    ((qmul_congr (.eqRefl _)
      ((multiply_body_at spanBody _ (var 0) _).eqTrans (qmul_congr (.eqRefl _) (span_body_at _ _ _ _ _ (var 0))))).eqTrans
      ((GaussianRationalFubini.row_entry (spanCellBody cB lB dB) _ (var 0) _).eqTrans
        (span_cell_at cB lB dB _ _ _ _ _ _ _ _ (var 0))).eqSymm)

/-- The coefficient of degree `d` of the derivation applied to the combination is the double sum of
the cells, rows first. -/
theorem raising_sum_cells (A B R N H b y K d i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] raisingSum cB lB dB (rowBuffer (rightMap A B R N (succ H)) i H) H b y K d ≐
      GaussianRationalFubini.rowFirst (spanCellBody cB lB dB) K N (cellData A B i H b y d) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold termsEqual
  ipra_enter [ha] with [hi]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_term_row cB lB dB _ _ _ _ _ _ _ _ _ (var 0) hi).eqTrans
      (GaussianRationalFubini.row_sum_at (spanCellBody cB lB dB) (var 0) _ _).eqSymm)

/-! ## The columns of the double sum -/

private theorem scale_left (c u e : PTm n) : Γ ⊢[PRAAx] qmul c (qmul u e) ≐ qmul u (qmul c e) :=
  (qmul_associative c u e).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative c u) (.eqRefl e)).eqTrans (qmul_associative u c e))

/-- The column `s` of the double sum is `A[i][s]` times the coefficient of degree `d` of the
derivation applied to the buffer of the row `s` of `B`. -/
theorem column_value (A B i H b y K d s : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (spanCellBody cB lB dB) s K (cellData A B i H b y d) ≐
      qmul (cell A i s) (raisingSum cB lB dB (rowBuffer B s H) H b y K d) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    (GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) (cell A i s) K
      (raisingData (rowBuffer B s H) H b y d))
  unfold termsEqual
  ipra_enter [ha]
  rw [← GaussianRationalFubini.column_body_at]
  refine (GaussianRationalFubini.column_entry (spanCellBody cB lB dB) (var 0) _ _).eqTrans
    ((span_cell_at cB lB dB _ _ _ _ _ _ _ (var 0) _).eqTrans
      (Prf.eqTrans ?_
        ((multiply_body_at (raisingBody cB lB dB) _ (var 0) _).eqTrans
          (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)))).eqSymm))
  unfold spanCell spanTerm raisingTerm eulerCoefficient
  exact (qmul_congr (.eqRefl _) (scale_left _ _ _)).eqTrans (scale_left _ _ _)

/-! ## The derivation kills the combination -/

/-- The derivation kills the buffer of every row `s < N` of `B`. -/
def rowsKilled (B H b y K N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    rowVanishes (derivedRow cB lB dB (rowBuffer (Syn.shift B) (var 0) (Syn.shift H)) (Syn.shift H) (Syn.shift b)
      (Syn.shift y) (Syn.shift K)) (Syn.shift H))

ipra_subst rowsKilled [subst_up_shift']

theorem rows_killed_at (B H b y K N s : PTm n) (h : Γ ⊢[PRAAx] rowsKilled cB lB dB B H b y K N)
    (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB (rowBuffer B s H) H b y K) H := by
  ipra_elim h at s with [hs] using [rowsKilled]

/-- The coefficient of every degree `d` of the derivation applied to the combination is zero. -/
theorem span_raising_zero (A B R N H b y K d i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (rows : Γ ⊢[PRAAx] rowsKilled cB lB dB B H b y K N) :
    Γ ⊢[PRAAx] raisingSum cB lB dB (rowBuffer (rightMap A B R N (succ H)) i H) H b y K d ≐ qzero := by
  refine (raising_sum_cells cB lB dB A B R N H b y K d i hi).eqTrans
    ((GaussianRationalFubini.fubini (spanCellBody cB lB dB) K N _).eqTrans
      (sum_zero_of_terms (GaussianRationalFubini.columnSumBody (spanCellBody cB lB dB)) N
        (pairT K (cellData A B i H b y d)) ?_))
  unfold zeroTerms
  ipra_enter [hs] with [rows]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (GaussianRationalFubini.column_sum_at (spanCellBody cB lB dB) (var 0) _ _).eqTrans
    ((column_value cB lB dB _ _ _ _ _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _)
        (killed_at cB lB dB _ _ _ _ _ _ (rows_killed_at cB lB dB _ _ _ _ _ _ _ rows hs))).eqTrans
        (qmul_zero_right _)))

/-- A finite sum of derivations that kills the buffer of every row of `B` kills the buffer of every
row of a combination `rightMap A B R N (H + 1)` of the rows of `B`. -/
theorem span_killed (A B R N H b y K i : PTm n) (hi : Γ ⊢[PRAAx] lt i R)
    (rows : Γ ⊢[PRAAx] rowsKilled cB lB dB B H b y K N) :
    Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB (rowBuffer (rightMap A B R N (succ H)) i H) H b y K) H := by
  unfold rowVanishes
  ipra_enter [he] with [hi, rows]
  exact (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqTrans
    (span_raising_zero cB lB dB _ _ _ _ _ _ _ _ (var 0) _ hi rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiSpan
