import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionTriangularIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionIntegerReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionExpansionTable

/-!
# The bounded integral right inverse of a Gaussian table with unitriangular pivot columns

`B` is a table of Gaussian scalar codes with `N` rows and `L` columns and `Pv` is a sequence of
`N` column indices. `pivotTriangular B Pv N L` is the bounded formula saying that

* every pivot column `Pv[s]`, `s < N`, is below `L`;
* for `t ≤ s < N` the canonical recoding of `B[t][Pv[s]]` is the identity entry `delta t s`:
  row `t` has the entry one at its own pivot column and the entry zero at the pivot columns of
  the later rows;
* for `s < t < N` the cell `B[t][Pv[s]]` is integral
  (`SourceCoefficientReductionIntegerReading.integral`).

It mentions only `B` and `Pv`. `pivotInverse B Pv N L` is a term in `B`, `Pv`, `N`, `L`: the
signed table obtained by forward substitution from the integers read from `B` on the pivot
columns.

`pivot_right_inverse`, for arbitrary terms in an arbitrary context: under
`pivotTriangular B Pv N L`, the table `pivotInverse B Pv N L` is a right inverse of `B` in the
format read by the integral certificate, and its code is below
`signedTableSearchBound L N cap` for every `cap` that is at least `(B + 1) ^ (N - 1)`, where `B`
is the code of the table itself. `pivot_inverse_small` bounds the magnitude of every cell of the
inverse by `(B + 1) ^ (N - 1)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg subst_integerPos subst_integerNeg integral subst_integral integral_of_reading
    integer_parts_of_reading integer_parts_le)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts signed_zero signed_one)
open SourceCoefficientReductionTriangularIdentity
  (pivotsBelow subst_pivotsBelow pivotSystem pivotReading rowReading unitDiagonal upperZero
    triangular_right_inverse)
open SourceCoefficientReductionExpansionTable (tableSmall rowSmall)
open SourceCoefficientReductionTriangularInverse
  (triangularInverse subst_triangularInverse triangular_inverse_code_lt_cap triangular_inverse_at
    inverse_cell_magnitude_le)
open SourceCoefficientReductionTriangularSolve (rowUpperZero lowerBounded rowBounded)
open TerminalDiagramRadix (entry_le_code)
open TerminalIntegralCoefficientCertificate (integerTable)
open TerminalSignedTableReading (signedTableSearchBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The hypothesis -/

/-- Row `t` on the pivot columns: identity entries from the diagonal on, integral cells before. -/
def pivotRow (B Pv N t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    ((le (Syn.shift t) (var 0) ⟶
        recode (cell (Syn.shift B) (Syn.shift t) (entry (Syn.shift Pv) (var 0))) ≐ delta (Syn.shift t) (var 0)) ⋏
      (lt (var 0) (Syn.shift t) ⟶ integral (cell (Syn.shift B) (Syn.shift t) (entry (Syn.shift Pv) (var 0))))))

/-- Every row below `N` satisfies `pivotRow`. -/
def pivotRows (B Pv N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ pivotRow (Syn.shift B) (Syn.shift Pv) (Syn.shift N) (var 0))

ipra_subst pivotRow [subst_up_shift', subst_lt, subst_le, subst_recode, subst_cell, subst_entry, subst_delta,
  subst_integral]
ipra_subst pivotRows [subst_up_shift', subst_lt, subst_pivotRow]

/-- The table `B` is unitriangular on the pivot columns `Pv`, with integral cells below the
diagonal. -/
def pivotTriangular (B Pv N L : PTm n) : Fm PTm n := pivotsBelow Pv N L ⋏ pivotRows B Pv N

ipra_subst pivotTriangular [subst_pivotsBelow, subst_pivotRows]

theorem pivot_identity_at (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) (hts : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] recode (cell B t (entry Pv s)) ≐ delta t s := by
  have rows : Γ ⊢[PRAAx] pivotRows B Pv N := h.andE₂
  have row : Γ ⊢[PRAAx] pivotRow B Pv N t := by ipra_elim rows at t with [ht] using [pivotRows]
  have both : Γ ⊢[PRAAx] (le t s ⟶ recode (cell B t (entry Pv s)) ≐ delta t s) ⋏
      (lt s t ⟶ integral (cell B t (entry Pv s))) := by
    ipra_elim row at s with [hs] using [pivotRow]
  exact .impE both.andE₁ hts

theorem pivot_integral_below (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) (hst : Γ ⊢[PRAAx] lt s t) :
    Γ ⊢[PRAAx] integral (cell B t (entry Pv s)) := by
  have rows : Γ ⊢[PRAAx] pivotRows B Pv N := h.andE₂
  have row : Γ ⊢[PRAAx] pivotRow B Pv N t := by ipra_elim rows at t with [ht] using [pivotRows]
  have both : Γ ⊢[PRAAx] (le t s ⟶ recode (cell B t (entry Pv s)) ≐ delta t s) ⋏
      (lt s t ⟶ integral (cell B t (entry Pv s))) := by
    ipra_elim row at s with [hs] using [pivotRow]
  exact .impE both.andE₂ hst

/-- Every cell on a pivot column is integral. -/
theorem pivot_integral (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) : Γ ⊢[PRAAx] integral (cell B t (entry Pv s)) := by
  refine .orE (lt_or_le s t) (pivot_integral_below B Pv N L t s h.wk ht.wk hs.wk Prf.hyp0) ?_
  have value := pivot_identity_at B Pv N L t s h.wk ht.wk hs.wk (Prf.hyp0 : le t s :: Γ ⊢[PRAAx] le t s)
  refine .orE (eq_or_ne t s) ?_ ?_
  · exact integral_of_reading _ one zero
      (value.wk.eqTrans ((delta_equal t s Prf.hyp0).eqTrans signed_one.eqSymm))
  · exact integral_of_reading _ zero zero
      (value.wk.eqTrans ((delta_unequal t s Prf.hyp0).eqTrans signed_zero.eqSymm))

/-! ## The signed table read from the pivot columns -/

/-- The signed pair read from a Gaussian scalar code. -/
def integerPair (q : PTm n) : PTm n := pairT (integerPos q) (integerNeg q)

ipra_subst integerPair [subst_pairT, subst_integerPos, subst_integerNeg]

private def readBody : PTm 3 := integerPair (cell (fstT (var 2)) (var 0) (entry (sndT (var 2)) (var 1)))

/-- The signed table with `N` rows and `N` columns whose cell `(t, s)` is the signed pair read
from `B[t][Pv[s]]`. -/
def pivotTable (B Pv N : PTm n) : PTm n := table readBody N N (pairT B Pv)

ipra_subst pivotTable [subst_table, subst_pairT]

theorem pivot_table_at (B Pv N t s : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] cell (pivotTable B Pv N) t s ≐ integerPair (cell B t (entry Pv s)) := by
  refine (table_lookup readBody N N (pairT B Pv) t s ht hs).eqTrans ?_
  simp only [readBody, subst_integerPair, subst_cell, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (integerPair (cell (var 0) (var 2) (entry (var 1) (var 3))) : PTm 4)
    with [fst_pair B Pv, snd_pair B Pv, .eqRefl t, .eqRefl s] using [subst_integerPair, subst_cell, subst_entry]

theorem pivot_table_pos (B Pv N t s : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] fstT (cell (pivotTable B Pv N) t s) ≐ integerPos (cell B t (entry Pv s)) :=
  (congrFst (pivot_table_at B Pv N t s ht hs)).eqTrans (fst_pair _ _)

theorem pivot_table_neg (B Pv N t s : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] sndT (cell (pivotTable B Pv N) t s) ≐ integerNeg (cell B t (entry Pv s)) :=
  (congrSnd (pivot_table_at B Pv N t s ht hs)).eqTrans (snd_pair _ _)

private theorem table_reading (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] recode (cell B t (entry Pv s)) ≐
      signed (fstT (cell (pivotTable B Pv N) t s)) (sndT (cell (pivotTable B Pv N) t s)) :=
  (show Γ ⊢[PRAAx] recode (cell B t (entry Pv s)) ≐
      signed (integerPos (cell B t (entry Pv s))) (integerNeg (cell B t (entry Pv s))) from
    pivot_integral B Pv N L t s h ht hs).eqTrans
    (signed_congr_parts (pivot_table_pos B Pv N t s ht hs).eqSymm (pivot_table_neg B Pv N t s ht hs).eqSymm)

private theorem table_diagonal (B Pv N L t : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] fstT (cell (pivotTable B Pv N) t t) ≐ succ (sndT (cell (pivotTable B Pv N) t t)) := by
  have value : Γ ⊢[PRAAx] recode (cell B t (entry Pv t)) ≐ signed one zero :=
    (pivot_identity_at B Pv N L t t h ht ht (le_refl t)).eqTrans
      ((delta_equal t t (.eqRefl t)).eqTrans signed_one.eqSymm)
  have parts := integer_parts_of_reading _ one zero value
  exact (pivot_table_pos B Pv N t t ht ht).eqTrans ((parts.andE₁.eqTrans (monus_zero one)).eqTrans
    (congrSucc ((pivot_table_neg B Pv N t t ht ht).eqTrans (parts.andE₂.eqTrans (zero_monus one))).eqSymm))

private theorem table_upper (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) (hts : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] fstT (cell (pivotTable B Pv N) t s) ≐ sndT (cell (pivotTable B Pv N) t s) := by
  have distinct : Γ ⊢[PRAAx] neg (t ≐ s) :=
    .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl s) hts.wk))
  have value : Γ ⊢[PRAAx] recode (cell B t (entry Pv s)) ≐ signed zero zero :=
    (pivot_identity_at B Pv N L t s h ht hs (le_of_lt hts)).eqTrans
      ((delta_unequal t s distinct).eqTrans signed_zero.eqSymm)
  have parts := integer_parts_of_reading _ zero zero value
  exact (pivot_table_pos B Pv N t s ht hs).eqTrans (parts.andE₁.eqTrans
    ((pivot_table_neg B Pv N t s ht hs).eqTrans parts.andE₂).eqSymm)

private theorem table_bound (B Pv N L t s : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] le (fstT (cell (pivotTable B Pv N) t s) + sndT (cell (pivotTable B Pv N) t s)) B :=
  le_congr (congrAdd (pivot_table_pos B Pv N t s ht hs) (pivot_table_neg B Pv N t s ht hs)).eqSymm (.eqRefl _)
    (le_trans (integer_parts_le _ _ _ (pivot_integral B Pv N L t s h ht hs))
      (le_trans (entry_le_code (entry B t) (entry Pv s)) (entry_le_code B t)))

/-- The signed table read from the pivot columns satisfies the hypothesis of the triangular
inverse. -/
theorem pivot_system_of_triangular (B Pv N L : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L) :
    Γ ⊢[PRAAx] pivotSystem B (pivotTable B Pv N) Pv N L := by
  refine .andI h.andE₁ (.andI ?_ (.andI ?_ ?_))
  · unfold pivotReading rowReading
    ipra_enter [ht, hs] with [h] using [subst_pivotTriangular, subst_pivotTable]
    exact table_reading _ _ _ _ (var 1) (var 0) h ht hs
  · unfold unitDiagonal
    ipra_enter [ht] with [h] using [subst_pivotTriangular, subst_pivotTable]
    exact table_diagonal _ _ _ _ (var 0) h ht
  · unfold upperZero rowUpperZero
    ipra_enter [ht, hs, hts] with [h] using [subst_pivotTriangular, subst_pivotTable]
    exact table_upper _ _ _ _ (var 1) (var 0) h ht hs hts

/-- The cells of the signed table read from the pivot columns have magnitude at most the code of
`B`. -/
theorem pivot_table_bounded (B Pv N L : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L) :
    Γ ⊢[PRAAx] lowerBounded (pivotTable B Pv N) N B := by
  unfold lowerBounded rowBounded
  ipra_enter [ht, hs] with [h] using [subst_pivotTriangular, subst_pivotTable]
  exact table_bound _ _ _ _ (var 1) (var 0) h ht (lt_of_lt_of_le hs (le_of_lt ht))

/-! ## The inverse -/

/-- The signed table with `L` rows and `N` columns computed by forward substitution from the
integers read from `B` on the pivot columns. -/
def pivotInverse (B Pv N L : PTm n) : PTm n := triangularInverse (pivotTable B Pv N) Pv N L

ipra_subst pivotInverse [subst_triangularInverse, subst_pivotTable]

/-- A Gaussian table that is unitriangular on its pivot columns, with integral cells below the
diagonal, has the bounded integral right inverse `pivotInverse B Pv N L`. -/
theorem pivot_right_inverse (B Pv N L cap : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (hcap : Γ ⊢[PRAAx] le (pw (succ B) (pred N)) cap) :
    Γ ⊢[PRAAx] lt (pivotInverse B Pv N L) (signedTableSearchBound L N cap) ⋏
      identityCells (rightMap B (integerTable (pivotInverse B Pv N L) L N) N L N) N :=
  .andI (triangular_inverse_code_lt_cap _ Pv N L B cap (pivot_table_bounded B Pv N L h) hcap)
    (triangular_right_inverse B _ Pv N L (pivot_system_of_triangular B Pv N L h))

private theorem pivot_inverse_cell_small (B Pv N L c j : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L)
    (hc : Γ ⊢[PRAAx] lt c L) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (fstT (cell (pivotInverse B Pv N L) c j) + sndT (cell (pivotInverse B Pv N L) c j))
      (pw (succ B) (pred N)) := by
  have read := triangular_inverse_at (pivotTable B Pv N) Pv N L c j hc hj
  exact le_congr (congrAdd (congrFst read) (congrSnd read)).eqSymm (.eqRefl _)
    (inverse_cell_magnitude_le (pivotTable B Pv N) Pv N B c j (pivot_table_bounded B Pv N L h))

/-- The cells of the inverse have magnitude at most `(B + 1) ^ (N - 1)`. -/
theorem pivot_inverse_small (B Pv N L : PTm n) (h : Γ ⊢[PRAAx] pivotTriangular B Pv N L) :
    Γ ⊢[PRAAx] tableSmall (pivotInverse B Pv N L) L N (pw (succ B) (pred N)) := by
  unfold tableSmall rowSmall
  ipra_enter [hc, hj] with [h] using [subst_pivotTriangular, subst_pivotInverse, pw, subst_ap2,
    PTm.subst_pred, ConciseIPRA.PTm.subst_succ]
  exact pivot_inverse_cell_small _ _ _ _ (var 1) (var 0) h hc hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotInverse
