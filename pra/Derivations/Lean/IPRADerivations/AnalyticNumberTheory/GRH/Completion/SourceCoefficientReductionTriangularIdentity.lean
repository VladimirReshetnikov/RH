import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionTriangularInverse

/-!
# A table that is unitriangular on its pivot columns has a bounded integral right inverse

Inputs, all arbitrary terms in an arbitrary context: a table `B` of Gaussian scalar codes with `N`
rows and `L` columns, a sequence `Pv` of `N` column indices below `L`, and a signed table `T` with
`N` rows and `N` columns. The hypothesis `pivotSystem B T Pv N L` says:

* every pivot column `Pv[s]`, `s < N`, is below `L`;
* `T` reads `B` on the pivot columns: the canonical recoding of `B[t][Pv[s]]` is the scalar of
  the signed pair `T[t][s]`, for `t, s < N`;
* `T[t][t]` is a signed pair of the integer one, and `T[t][s]` is a signed pair of the integer
  zero for `t < s < N`: row `t` has the entry one at its own pivot column and the entry zero at
  the pivot columns of the later rows.

Nothing is assumed about the other columns of `B`.

`triangular_right_inverse`: under `pivotSystem B T Pv N L`, the signed table
`triangularInverse T Pv N L` (a term, computed by forward substitution and supported on the pivot
columns) is a right inverse of `B` in the format read by the integral certificate:

    identityCells (rightMap B (integerTable (triangularInverse T Pv N L) L N) N L N) N.

`triangular_right_inverse_bounded` adds the code bound: if moreover the cells of `T` strictly
below the diagonal have magnitude at most `M`, the code of the inverse is below
`signedTableSearchBound L N ((M + 1) ^ (N - 1))`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionTriangularIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalCurveFibers (gaussian_one_nonzero)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup delta delta_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (canonical_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarBody scalarData scalar_body_at zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells identityRow)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionSignedScalar
  (signed signed_canonical signed_congr signed_congr_parts signed_mul signed_zero signed_one signed_of_equal
    signed_of_succ signed_sum)
open SourceCoefficientReductionTriangularInverse
  (pivotIndex pivot_index_le pivot_index_hit pivot_index_miss inverseCell triangularInverse
    triangular_inverse_at inverse_scalar_found inverse_scalar_missing triangular_inverse_code_lt)
open SourceCoefficientReductionTriangularSolve
  (solutionColumn posBody negBody rowData pos_body_at neg_body_at rowUpperZero row_upper_zero_at
    solution_row_identity lowerBounded)
open TerminalIntegralCoefficientCertificate (integerTable integer_at)
open TerminalSignedTableReading (signedTableSearchBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The hypothesis -/

/-- Row `t` of `T` reads row `t` of `B` on the pivot columns. -/
def rowReading (B T Pv N t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    recode (cell (Syn.shift B) (Syn.shift t) (entry (Syn.shift Pv) (var 0))) ≐
      signed (fstT (cell (Syn.shift T) (Syn.shift t) (var 0))) (sndT (cell (Syn.shift T) (Syn.shift t) (var 0))))

/-- `T` reads `B` on the pivot columns. -/
def pivotReading (B T Pv N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    rowReading (Syn.shift B) (Syn.shift T) (Syn.shift Pv) (Syn.shift N) (var 0))

/-- The diagonal cells of `T` are signed pairs of the integer one. -/
def unitDiagonal (T N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    fstT (cell (Syn.shift T) (var 0) (var 0)) ≐ succ (sndT (cell (Syn.shift T) (var 0) (var 0))))

/-- The cells of `T` to the right of the diagonal are signed pairs of the integer zero. -/
def upperZero (T N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ rowUpperZero (Syn.shift T) (Syn.shift N) (var 0))

/-- The pivot columns are below `L`. -/
def pivotsBelow (Pv N L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ lt (entry (Syn.shift Pv) (var 0)) (Syn.shift L))

ipra_subst rowReading [subst_up_shift']
ipra_subst pivotReading [subst_up_shift']
ipra_subst unitDiagonal [subst_up_shift']
ipra_subst upperZero [subst_up_shift']
ipra_subst pivotsBelow [subst_up_shift']

/-- The table `B` is unitriangular on the pivot columns `Pv`, with the integer reading `T`. -/
def pivotSystem (B T Pv N L : PTm n) : Fm PTm n :=
  pivotsBelow Pv N L ⋏ (pivotReading B T Pv N ⋏ (unitDiagonal T N ⋏ upperZero T N))

ipra_subst pivotSystem

theorem pivot_below (B T Pv N L s : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hs : Γ ⊢[PRAAx] lt s N) : Γ ⊢[PRAAx] lt (entry Pv s) L := by
  have h : Γ ⊢[PRAAx] pivotsBelow Pv N L := sys.andE₁
  ipra_elim h at s with [hs] using [pivotsBelow]

theorem pivot_reading_at (B T Pv N L t s : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] recode (cell B t (entry Pv s)) ≐ signed (fstT (cell T t s)) (sndT (cell T t s)) := by
  have h : Γ ⊢[PRAAx] pivotReading B T Pv N := sys.andE₂.andE₁
  have row : Γ ⊢[PRAAx] rowReading B T Pv N t := by ipra_elim h at t with [ht] using [pivotReading]
  ipra_elim row at s with [hs] using [rowReading]

theorem unit_diagonal_at (B T Pv N L t : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) : Γ ⊢[PRAAx] fstT (cell T t t) ≐ succ (sndT (cell T t t)) := by
  have h : Γ ⊢[PRAAx] unitDiagonal T N := sys.andE₂.andE₂.andE₁
  ipra_elim h at t with [ht] using [unitDiagonal]

theorem row_upper_zero (B T Pv N L t : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (ht : Γ ⊢[PRAAx] lt t N) : Γ ⊢[PRAAx] rowUpperZero T N t := by
  have h : Γ ⊢[PRAAx] upperZero T N := sys.andE₂.andE₂.andE₂
  ipra_elim h at t with [ht] using [upperZero]

/-! ## The pivot columns are distinct -/

private theorem pivots_ordered_distinct (B T Pv N L s t : PTm n)
    (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L) (hst : Γ ⊢[PRAAx] lt s t) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] neg (entry Pv s ≐ entry Pv t) := by
  have hs : Γ ⊢[PRAAx] lt s N := lt_of_lt_of_le hst (le_of_lt ht)
  have off := (pivot_reading_at B T Pv N L s t sys hs ht).eqTrans
    (signed_of_equal (row_upper_zero_at T N s t (row_upper_zero B T Pv N L s sys hs) ht hst))
  have on := (pivot_reading_at B T Pv N L s s sys hs hs).eqTrans
    (signed_of_succ (unit_diagonal_at B T Pv N L s sys hs))
  refine .impI (.impE gaussian_one_nonzero ?_)
  exact on.wk.eqSymm.eqTrans ((recode_congr (entry_congr (.eqRefl (entry B s)) Prf.hyp0)).eqTrans off.wk)

/-- Two positions below `N` with the same pivot column are equal. -/
theorem pivots_injective (B T Pv N L s t : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hs : Γ ⊢[PRAAx] lt s N) (ht : Γ ⊢[PRAAx] lt t N) (e : Γ ⊢[PRAAx] entry Pv s ≐ entry Pv t) :
    Γ ⊢[PRAAx] s ≐ t :=
  .orE (lt_or_le s t)
    (.botE _ (.impE (pivots_ordered_distinct B T Pv N L s t sys.wk Prf.hyp0 ht.wk) e.wk))
    (.orE (lt_or_eq_of_le (Prf.hyp0 : le t s :: Γ ⊢[PRAAx] le t s))
      (.botE _ (.impE (pivots_ordered_distinct B T Pv N L t s sys.wk.wk Prf.hyp0 hs.wk.wk) e.wk.wk.eqSymm))
      Prf.hyp0.eqSymm)

/-! ## The selection table and the solution table -/

private def selectorBody : PTm 3 := delta (var 0) (entry (var 2) (var 1))

/-- The Gaussian table with `L` rows and `N` columns whose cell `(c, s)` is one if `c` is the pivot
column `Pv[s]` and zero otherwise. -/
def selector (Pv N L : PTm n) : PTm n := table selectorBody L N Pv

ipra_subst selector

theorem selector_at (Pv N L c s : PTm n) (hc : Γ ⊢[PRAAx] lt c L) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] cell (selector Pv N L) c s ≐ delta c (entry Pv s) := by
  simpa [selector, selectorBody] using table_lookup selectorBody L N Pv c s hc hs

/-- The scalar of the entry `s` of the solution column `j`. -/
def solutionScalar (T N j s : PTm n) : PTm n :=
  signed (fstT (entry (solutionColumn T N j) s)) (sndT (entry (solutionColumn T N j) s))

ipra_subst solutionScalar

private def solutionBody : PTm 3 := entry (solutionColumn (fstT (var 2)) (sndT (var 2)) (var 1)) (var 0)

/-- The signed table with `N` rows and `N` columns whose column `j` is the solution column `j`. -/
def solutionTable (T N : PTm n) : PTm n := table solutionBody N N (pairT T N)

ipra_subst solutionTable

theorem solution_table_at (T N s j : PTm n) (hs : Γ ⊢[PRAAx] lt s N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (solutionTable T N) s j ≐ entry (solutionColumn T N j) s := by
  refine (table_lookup solutionBody N N (pairT T N) s j hs hj).eqTrans ?_
  simp [solutionBody]
  ipra_congr (entry (solutionColumn (var 0) (var 1) (var 2)) (var 3) : PTm 4)
    with [fst_pair T N, snd_pair T N, .eqRefl j, .eqRefl s]

theorem solution_scalar_at (T N s j : PTm n) (hs : Γ ⊢[PRAAx] lt s N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (integerTable (solutionTable T N) N N) s j ≐ solutionScalar T N j s :=
  (integer_at (solutionTable T N) N N s j hs hj).eqTrans
    (signed_congr_parts (congrFst (solution_table_at T N s j hs hj)) (congrSnd (solution_table_at T N s j hs hj)))

private def columnScalarBody : PTm 2 :=
  solutionScalar (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem column_scalar_at (T N j s : PTm n) :
    Γ ⊢[PRAAx] inst2 columnScalarBody s (pairT T (pairT N j)) ≐ solutionScalar T N j s := by
  simp [columnScalarBody, inst2]
  have tail := snd_pair (Γ := Γ) T (pairT N j)
  ipra_congr (solutionScalar (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair T (pairT N j), tail.fstE, tail.sndE, .eqRefl s]

theorem delta_symm (a b : PTm n) : Γ ⊢[PRAAx] delta a b ≐ delta b a :=
  .orE (eq_or_ne a b)
    ((delta_equal a b Prf.hyp0).eqTrans (delta_equal b a Prf.hyp0.eqSymm).eqSymm)
    ((delta_unequal a b Prf.hyp0).eqTrans
      (delta_unequal b a (.impI (.impE Prf.hyp1 Prf.hyp0.eqSymm))).eqSymm)

/-! ## The inverse as the selection of the solution -/

/-- Every cell of the embedded inverse is the cell of the product of the selection table with the
embedded solution table. -/
theorem inverse_as_selection (B T Pv N L c j : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hc : Γ ⊢[PRAAx] lt c L) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (integerTable (triangularInverse T Pv N L) L N) c j ≐
      cell (rightMap (selector Pv N L) (integerTable (solutionTable T N) N N) L N N) c j := by
  have read : Γ ⊢[PRAAx] cell (integerTable (triangularInverse T Pv N L) L N) c j ≐
      signed (fstT (inverseCell T Pv N c j)) (sndT (inverseCell T Pv N c j)) :=
    (integer_at _ L N c j hc hj).eqTrans
      (signed_congr_parts (congrFst (triangular_inverse_at T Pv N L c j hc hj))
        (congrSnd (triangular_inverse_at T Pv N L c j hc hj)))
  refine read.eqTrans (.eqTrans ?_ (right_map_cell _ _ L N N c j hc hj).eqSymm)
  refine .orE (lt_or_eq_of_le (pivot_index_le (Γ := Γ) Pv N c)) ?_ ?_
  · have found : lt (pivotIndex Pv N c) N :: Γ ⊢[PRAAx] lt (pivotIndex Pv N c) N := Prf.hyp0
    have terms : lt (pivotIndex Pv N c) N :: Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody
        (GaussianRationalMatrixFiniteSums.deltaBody columnScalarBody) N
        (scalarData (selector Pv N L) (integerTable (solutionTable T N) N N) c j)
        (pairT (pivotIndex Pv N c) (pairT T (pairT N j))) := by
      have sys' := sys.wk (ψ := lt (pivotIndex Pv N c) N)
      have hc' := hc.wk (ψ := lt (pivotIndex Pv N c) N)
      have hj' := hj.wk (ψ := lt (pivotIndex Pv N c) N)
      unfold GaussianRationalFiniteSum.termsEqual
      ipra_enter [hs] with [sys', hc', hj', found]
      have hit := pivot_index_hit _ _ _ found
      refine (scalar_body_at _ _ _ _ (var 0)).eqTrans
        ((qmul_congr ((selector_at _ _ _ _ (var 0) hc' hs).eqTrans ?_)
          ((solution_scalar_at _ _ (var 0) _ hs hj').eqTrans (column_scalar_at _ _ _ (var 0)).eqSymm)).eqTrans
          (GaussianRationalMatrixFiniteSums.delta_body_at columnScalarBody _ (var 0) _).eqSymm)
      refine .orE (eq_or_ne (pivotIndex (Syn.shift Pv) (Syn.shift N) (Syn.shift c)) (var 0)) ?_ ?_
      · exact (delta_equal _ _ (hit.wk.eqSymm.eqTrans (entry_congr (.eqRefl _) Prf.hyp0))).eqTrans
          (delta_equal _ _ Prf.hyp0).eqSymm
      · refine (delta_unequal _ _ (.impI (.impE Prf.hyp1 ?_))).eqTrans
          (delta_unequal _ _ Prf.hyp0).eqSymm
        exact pivots_injective _ _ _ _ _ _ (var 0) sys'.wk.wk found.wk.wk hs.wk.wk (hit.wk.wk.eqTrans Prf.hyp0)
    have value := GaussianRationalMatrixFiniteSums.sum_delta_canonical columnScalarBody N (pivotIndex Pv N c)
      (pairT T (pairT N j)) found
      (canonical_congr (column_scalar_at T N j _) (signed_canonical _ _))
    exact (inverse_scalar_found T Pv N c j found).eqTrans
      (((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
        (value.eqTrans (column_scalar_at T N j _))).eqSymm)
  · have missing : (pivotIndex Pv N c ≐ N) :: Γ ⊢[PRAAx] pivotIndex Pv N c ≐ N := Prf.hyp0
    have terms : (pivotIndex Pv N c ≐ N) :: Γ ⊢[PRAAx] zeroTerms scalarBody N
        (scalarData (selector Pv N L) (integerTable (solutionTable T N) N N) c j) := by
      have hc' := hc.wk (ψ := pivotIndex Pv N c ≐ N)
      unfold zeroTerms
      ipra_enter [hs] with [hc', missing]
      exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
        ((qmul_congr ((selector_at _ _ _ _ (var 0) hc' hs).eqTrans
          (delta_unequal _ _ (.impI (.impE (pivot_index_miss _ _ _ (var 0) missing hs).wk Prf.hyp0.eqSymm))))
          (.eqRefl _)).eqTrans (qmul_zero_left _))
    exact (inverse_scalar_missing T Pv N c j missing).eqTrans (sum_zero_of_terms _ _ _ terms).eqSymm

/-! ## The table on its pivot columns -/

private def pivotCellBody : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem pivot_cell_at (B i c : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotCellBody c (pairT B i) ≐ cell B i c := by
  simp [pivotCellBody, inst2]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [fst_pair B i, snd_pair B i, .eqRefl c]

/-- The product of `B` with the selection table reads the signed table `T`. -/
theorem pivot_block_at (B T Pv N L i s : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hi : Γ ⊢[PRAAx] lt i N) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] cell (rightMap B (selector Pv N L) N L N) i s ≐
      signed (fstT (cell T i s)) (sndT (cell T i s)) := by
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody
      (GaussianRationalMatrixFiniteSums.deltaBody pivotCellBody) L
      (scalarData B (selector Pv N L) i s) (pairT (entry Pv s) (pairT B i)) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hc] with [hs]
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) ((selector_at _ _ _ (var 0) _ hc hs).eqTrans (delta_symm _ _))).eqTrans
        ((qmul_commutative _ _).eqTrans
          ((qmul_congr (.eqRefl _) (pivot_cell_at _ _ (var 0)).eqSymm).eqTrans
            (GaussianRationalMatrixFiniteSums.delta_body_at pivotCellBody _ (var 0) _).eqSymm)))
  exact (right_map_cell B _ N L N i s hi hs).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      ((GaussianRationalMatrixFiniteSums.sum_delta pivotCellBody L (entry Pv s) (pairT B i)
          (pivot_below B T Pv N L s sys hs)).eqTrans
        ((recode_congr (pivot_cell_at B i _)).eqTrans (pivot_reading_at B T Pv N L i s sys hi hs))))

/-! ## The product with the inverse -/

theorem signed_bit (i j : PTm n) : Γ ⊢[PRAAx] signed (eqb i j) zero ≐ delta i j :=
  .orE (eq_or_ne i j)
    ((signed_congr_parts (eqb_of_eq Prf.hyp0) (.eqRefl _)).eqTrans
      (signed_one.eqTrans (delta_equal i j Prf.hyp0).eqSymm))
    ((signed_congr_parts (eqb_of_ne Prf.hyp0) (.eqRefl _)).eqTrans
      (signed_zero.eqTrans (delta_unequal i j Prf.hyp0).eqSymm))

/-- The cell `(i, j)` of the product of `B` with the embedded inverse is the identity entry. -/
theorem inverse_product_at (B T Pv N L i j : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap B (integerTable (triangularInverse T Pv N L) L N) N L N) i j ≐ delta i j := by
  have replaced : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody scalarBody L
      (scalarData B (integerTable (triangularInverse T Pv N L) L N) i j)
      (scalarData B (rightMap (selector Pv N L) (integerTable (solutionTable T N) N N) L N N) i j) := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hc] with [sys, hj]
    exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (inverse_as_selection _ _ _ _ _ (var 0) _ sys hc hj)).eqTrans
        (scalar_body_at _ _ _ _ (var 0)).eqSymm)
  have identity := solution_row_identity T N j i hi (unit_diagonal_at B T Pv N L i sys hi)
    (row_upper_zero B T Pv N L i sys hi)
  refine (right_map_cell B _ N L N i j hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ replaced).eqTrans
      ((right_map_cell B _ N L N i j hi hj).eqSymm.eqTrans
        ((right_map_assoc_at B (selector Pv N L) (integerTable (solutionTable T N) N N) N L N N i j hi
            hj).eqSymm.eqTrans
          ((right_map_cell _ _ N N N i j hi hj).eqTrans
            ((signed_sum scalarBody posBody negBody N _ (rowData T (solutionColumn T N j) i) ?_).eqTrans
              ((signed_congr ((add_zero _).eqTrans identity)).eqTrans (signed_bit i j)))))))
  ipra_enter [hs] with [sys, hi, hj]
  exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (pivot_block_at _ _ _ _ _ _ (var 0) sys hi hs)
        (solution_scalar_at _ _ (var 0) _ hs hj)).eqTrans
      ((signed_mul _ _ _ _).eqTrans
        (signed_congr_parts (pos_body_at _ _ _ _).eqSymm (neg_body_at _ _ _ _).eqSymm)))

/-- A table that is unitriangular on its pivot columns has the signed table
`triangularInverse T Pv N L` as a right inverse, in the format read by the integral certificate. -/
theorem triangular_right_inverse (B T Pv N L : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L) :
    Γ ⊢[PRAAx] identityCells (rightMap B (integerTable (triangularInverse T Pv N L) L N) N L N) N := by
  unfold identityCells identityRow
  ipra_enter [hi, hj] with [sys]
  exact (recode_congr (inverse_product_at _ _ _ _ _ (var 1) (var 0) sys hi hj)).eqTrans
    (recode_eq _ (delta_canonical _ _))

/-- The right inverse and its code bound: if the cells of `T` strictly below the diagonal have
magnitude at most `M`, the inverse is below the bound that the certificate search uses for a
signed table with `L` rows, `N` columns and entry cap `(M + 1) ^ (N - 1)`. -/
theorem triangular_right_inverse_bounded (B T Pv N L M : PTm n)
    (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L) (hb : Γ ⊢[PRAAx] lowerBounded T N M) :
    Γ ⊢[PRAAx] lt (triangularInverse T Pv N L) (signedTableSearchBound L N (pw (succ M) (pred N))) ⋏
      identityCells (rightMap B (integerTable (triangularInverse T Pv N L) L N) N L N) N :=
  .andI (triangular_inverse_code_lt T Pv N L M hb) (triangular_right_inverse B T Pv N L sys)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionTriangularIdentity
