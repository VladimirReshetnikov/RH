import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiClass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiSolutionUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionTriangularIdentity
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-!
# A row annihilated by the triangular inverse vanishes at the pivot columns

Let `sys : pivotSystem B T Pv N (H + 1)` and let
`Û = integerTable (triangularInverse T Pv N (H + 1)) (H + 1) N` be the triangular right inverse of
`B` on the pivot columns `Pv`. For a coefficient buffer `X` of horizon `H`:

* `pivot_null_of_annihilated`: if `Σ_{c ≤ H} X[c] · Û[c][s] = 0` for every `s < N`
  (`SourceCoefficientReductionSemiClass.annihilated`), then the coefficient of `X` at every pivot
  column `Pv[s]`, `s < N`, is zero as a Gaussian rational (`pivotNull X H Pv N`).

Hence uniqueness on the pivot columns gives uniqueness against the inverse:

* `pivotUniqueness H b Rc q M B R N Pv`: every buffer of the class `semiClass` whose coefficients at
  the pivot columns are zero is null;
* `uniqueness_of_pivot_uniqueness`: under `pivotSystem B' T Pv N (H + 1)`, `pivotUniqueness` gives
  `uniqueness H b Rc q M B R N Û`.

The statements are for arbitrary terms in an arbitrary context.

The proof. The inverse is the selection of the solution table `V` of the forward substitution
(`inverse_as_selection`), so the pairing of `X` with the column `j` of `Û` is
`Σ_{s < N} x_s · V[s][j]` with `x_s` the coefficient of `X` at `Pv[s]` (`inverse_dot`,
`selection_cell`). The table `V` is unitriangular
(`SourceCoefficientReductionSemiSolutionUnit`): `V[s][j] = 0` for `s < j` and `V[j][j] = 1`. So the
equations for `j = N - 1, N - 2, …` give `x_j = 0` one after the other; this is an induction on `k`
for the bounded formula `tailNull` (the entries `x_s` with `N ≤ s + k` are zero).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiPivotNull

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarBody scalarData subst_scalarData scalar_body_at scalarDot subst_scalarDot)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq recode_canonical)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionSemiClass
  (pairing pairingBody pairingData subst_pairingData pairing_body_at pairingTerm annihilated subst_annihilated
    annihilated_at semiClass subst_semiClass rowNull subst_rowNull uniqueness)
open SourceCoefficientReductionSemiSolutionUnit (solution_zero_above solution_unit_diagonal)
open SourceCoefficientReductionSignedScalar (signed_of_equal signed_of_succ)
open SourceCoefficientReductionTriangularIdentity
  (pivotSystem subst_pivotSystem pivot_below selector subst_selector selector_at solutionTable subst_solutionTable
    solution_scalar_at inverse_as_selection delta_symm)
open SourceCoefficientReductionTriangularInverse (triangularInverse subst_triangularInverse)
open TerminalIntegralCoefficientCertificate (integerTable subst_integerTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deltaBody" => GaussianRationalMatrixFiniteSums.deltaBody

/-! ## The pivot columns of a row -/

/-- The program that reads the cell `(i, c)` of the table `A` from the data `pairT A i`. -/
def cellReader : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

theorem cell_reader_at (A i c : PTm n) : Γ ⊢[PRAAx] inst2 cellReader c (pairT A i) ≐ cell A i c := by
  simp only [cellReader, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [fst_pair A i, snd_pair A i, .eqRefl c]
    using [subst_cell]

private theorem selection_term (A Pv N L i s c : PTm n) (hc : Γ ⊢[PRAAx] lt c L) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] inst2 scalarBody c (scalarData A (selector Pv N L) i s) ≐
      inst2 (deltaBody cellReader) c (pairT (entry Pv s) (pairT A i)) :=
  (scalar_body_at _ _ i s c).eqTrans
    ((qmul_congr (.eqRefl _) ((selector_at Pv N L c s hc hs).eqTrans (delta_symm _ _))).eqTrans
      ((qmul_commutative _ _).eqTrans
        ((qmul_congr (.eqRefl _) (cell_reader_at A i c).eqSymm).eqTrans
          (GaussianRationalMatrixFiniteSums.delta_body_at cellReader _ c _).eqSymm)))

/-- The cell `(i, s)` of the product of a table `A` with the selector of the pivot columns is the
canonical form of the cell of `A` at the pivot column `Pv[s]`. -/
theorem selection_cell (A Pv N L R i s : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hs : Γ ⊢[PRAAx] lt s N)
    (below : Γ ⊢[PRAAx] lt (entry Pv s) L) :
    Γ ⊢[PRAAx] cell (rightMap A (selector Pv N L) R L N) i s ≐ recode (cell A i (entry Pv s)) := by
  have terms : Γ ⊢[PRAAx] termsEqual scalarBody (deltaBody cellReader) L (scalarData A (selector Pv N L) i s)
      (pairT (entry Pv s) (pairT A i)) := by
    unfold termsEqual
    ipra_enter [hc] with [hs] using [subst_scalarData, subst_selector, subst_pairT, subst_entry, subst_lt]
    exact selection_term _ _ _ _ _ _ (var 0) hc hs
  exact (right_map_cell A (selector Pv N L) R L N i s hi hs).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      ((GaussianRationalMatrixFiniteSums.sum_delta cellReader L (entry Pv s) (pairT A i) below).eqTrans
        (recode_congr (cell_reader_at A i (entry Pv s)))))

/-! ## The inverse as the selection of the solution -/

private theorem inverse_term (A B T Pv N L i s c : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hc : Γ ⊢[PRAAx] lt c L) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] inst2 scalarBody c (scalarData A (integerTable (triangularInverse T Pv N L) L N) i s) ≐
      inst2 scalarBody c
        (scalarData A (rightMap (selector Pv N L) (integerTable (solutionTable T N) N N) L N N) i s) :=
  (scalar_body_at _ _ i s c).eqTrans
    ((qmul_congr (.eqRefl _) (inverse_as_selection B T Pv N L c s sys hc hs)).eqTrans
      (scalar_body_at _ _ i s c).eqSymm)

/-- The product of a row of `A` with a column of the triangular inverse is the product of the pivot
columns of the row with the column of the solution table. -/
theorem inverse_dot (A B T Pv N L R i s : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N L)
    (hi : Γ ⊢[PRAAx] lt i R) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] scalarDot A (integerTable (triangularInverse T Pv N L) L N) L i s ≐
      scalarDot (rightMap A (selector Pv N L) R L N) (integerTable (solutionTable T N) N N) N i s := by
  have terms : Γ ⊢[PRAAx] termsEqual scalarBody scalarBody L
      (scalarData A (integerTable (triangularInverse T Pv N L) L N) i s)
      (scalarData A (rightMap (selector Pv N L) (integerTable (solutionTable T N) N N) L N N) i s) := by
    unfold termsEqual
    ipra_enter [hc] with [sys, hs] using [subst_pivotSystem, subst_scalarData, subst_integerTable,
      subst_triangularInverse, subst_rightMap, subst_selector, subst_solutionTable, subst_lt]
    exact inverse_term _ _ _ _ _ _ _ _ (var 0) sys hc hs
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((right_map_cell A (rightMap (selector Pv N L) (integerTable (solutionTable T N) N N) L N N) R L N i s hi
        hs).eqSymm.eqTrans
      ((right_map_assoc_at A (selector Pv N L) (integerTable (solutionTable T N) N N) R L N N i s hi hs).eqSymm.eqTrans
        (right_map_cell (rightMap A (selector Pv N L) R L N) (integerTable (solutionTable T N) N N) R N N i s hi
          hs)))

/-! ## The solution table is unitriangular -/

theorem solution_cell_above (T N t j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N)
    (htj : Γ ⊢[PRAAx] lt t j) : Γ ⊢[PRAAx] cell (integerTable (solutionTable T N) N N) t j ≐ qzero :=
  (solution_scalar_at T N t j ht hj).eqTrans (signed_of_equal (solution_zero_above T N j t htj ht))

theorem solution_cell_diagonal (T N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (integerTable (solutionTable T N) N N) j j ≐ qone :=
  (solution_scalar_at T N j j hj hj).eqTrans (signed_of_succ (solution_unit_diagonal T N j hj))

/-! ## A row annihilated by a unitriangular table -/

/-- The entries `s < N` of the row `i` of `Z` with `N ≤ s + k` are zero as Gaussian rationals. -/
def tailNull (Z i N k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ (le (Syn.shift N) (var 0 + Syn.shift k) ⟶
    recode (cell (Syn.shift Z) (Syn.shift i) (var 0)) ≐ qzero))

ipra_subst tailNull [subst_up_shift', subst_lt, subst_le, subst_recode, subst_cell, subst_qzero, PTm.subst_add]

theorem tail_null_at (Z i N k s : PTm n) (h : Γ ⊢[PRAAx] tailNull Z i N k) (hs : Γ ⊢[PRAAx] lt s N)
    (hk : Γ ⊢[PRAAx] le N (s + k)) : Γ ⊢[PRAAx] recode (cell Z i s) ≐ qzero := by
  ipra_elim h at s with [hs, hk] using [tailNull, subst_recode, subst_cell, subst_qzero, PTm.subst_add]

/-- The product of the row `i` of `Z` with every one of the first `N` columns of `W` is zero. -/
def dotsNull (Z W N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    scalarDot (Syn.shift Z) (Syn.shift W) (Syn.shift N) (Syn.shift i) (var 0) ≐ qzero)

ipra_subst dotsNull [subst_up_shift', subst_lt, subst_scalarDot, subst_qzero]

theorem dots_null_at (Z W N i j : PTm n) (h : Γ ⊢[PRAAx] dotsNull Z W N i) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] scalarDot Z W N i j ≐ qzero := by
  ipra_elim h at j with [hj] using [dotsNull, subst_scalarDot, subst_qzero]

private theorem column_term (Z T N i j k s : PTm n) (ih : Γ ⊢[PRAAx] tailNull Z i N k)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] le N (j + succ k)) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] inst2 scalarBody s (scalarData Z (integerTable (solutionTable T N) N N) i j) ≐
      inst2 (deltaBody cellReader) s (pairT j (pairT Z i)) := by
  have left := scalar_body_at (Γ := Γ) Z (integerTable (solutionTable T N) N N) i j s
  have right := (GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) cellReader j s (pairT Z i)).eqTrans
    (qmul_congr (.eqRefl _) (cell_reader_at Z i s))
  refine left.eqTrans (Prf.eqTrans ?_ right.eqSymm)
  refine .orE (lt_or_le s j) ?_ ?_
  · exact ((qmul_congr (.eqRefl _) (solution_cell_above T N s j hs.wk hj.wk Prf.hyp0)).eqTrans
      (qmul_zero_right _)).eqTrans
      ((qmul_congr (delta_unequal j s (Order.ne_symm (Common.ne_of_lt Prf.hyp0))) (.eqRefl _)).eqTrans
        (qmul_zero_left _)).eqSymm
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : le j s :: Γ ⊢[PRAAx] le j s)) ?_ ?_
    · have later : lt j s :: le j s :: Γ ⊢[PRAAx] le N (s + k) :=
        le_trans hk.wk.wk (le_congr (by ipra_ring) (.eqRefl _)
          (Common.add_le_add (Prf.hyp0 : lt j s :: le j s :: Γ ⊢[PRAAx] le (succ j) s) (le_refl k)))
      have zero := tail_null_at Z i N k s ih.wk.wk hs.wk.wk later
      exact ((qmul_recode_left _ _).eqSymm.eqTrans ((qmul_congr zero (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
        ((qmul_congr (delta_unequal j s (Common.ne_of_lt Prf.hyp0)) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm
    · have same : (j ≐ s) :: le j s :: Γ ⊢[PRAAx] j ≐ s := Prf.hyp0
      have unit : (j ≐ s) :: le j s :: Γ ⊢[PRAAx] cell (integerTable (solutionTable T N) N N) s j ≐ qone :=
        (entry_congr (entry_congr (.eqRefl _) same.eqSymm) (.eqRefl j)).eqTrans
          (solution_cell_diagonal T N j hj.wk.wk)
      exact ((qmul_congr (.eqRefl _) unit).eqTrans (qmul_commutative _ _)).eqTrans
        (qmul_congr (delta_equal j s same) (.eqRefl _)).eqSymm

private theorem column_null (Z T N i j k : PTm n)
    (dots : Γ ⊢[PRAAx] dotsNull Z (integerTable (solutionTable T N) N N) N i)
    (ih : Γ ⊢[PRAAx] tailNull Z i N k) (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] le N (j + succ k)) :
    Γ ⊢[PRAAx] recode (cell Z i j) ≐ qzero := by
  have terms : Γ ⊢[PRAAx] termsEqual scalarBody (deltaBody cellReader) N
      (scalarData Z (integerTable (solutionTable T N) N N) i j) (pairT j (pairT Z i)) := by
    unfold termsEqual
    ipra_enter [hs] with [ih, hj, hk] using [subst_tailNull, subst_scalarData, subst_integerTable,
      subst_solutionTable, subst_pairT, subst_lt, subst_le, PTm.subst_add, ConciseIPRA.PTm.subst_succ]
    exact column_term _ _ _ _ _ _ (var 0) ih hj hk hs
  exact (recode_congr (cell_reader_at Z i j)).eqSymm.eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_delta cellReader N j (pairT Z i) hj).eqSymm.eqTrans
      ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqSymm.eqTrans
        (dots_null_at Z _ N i j dots hj)))

private def tailSyntax (Z i N k : PTm n) : BFm n :=
  .all N (.imp (.le (Syn.shift N) (var 0 + Syn.shift k))
    (.eq (recode (cell (Syn.shift Z) (Syn.shift i) (var 0))) qzero))

private theorem tail_formula (Z i N k : PTm n) : formula (tailSyntax Z i N k) = tailNull Z i N k := rfl

private theorem tail_base (Z i N : PTm n) : Γ ⊢[PRAAx] tailNull Z i N zero := by
  unfold tailNull
  ipra_enter [hs, hk] using [subst_recode, subst_cell, subst_qzero, PTm.subst_add, ConciseIPRA.PTm.subst_zero]
  exact le_lt_absurd _ (le_congr (.eqRefl _) (add_zero _) hk) hs

private theorem tail_next (Z T N i k : PTm n)
    (dots : Γ ⊢[PRAAx] dotsNull Z (integerTable (solutionTable T N) N N) N i)
    (ih : Γ ⊢[PRAAx] tailNull Z i N k) : Γ ⊢[PRAAx] tailNull Z i N (succ k) := by
  unfold tailNull
  ipra_enter [hs, hk] with [dots, ih] using [subst_dotsNull, subst_tailNull, subst_integerTable,
    subst_solutionTable, subst_recode, subst_cell, subst_qzero, PTm.subst_add, ConciseIPRA.PTm.subst_succ]
  exact column_null _ _ _ _ (var 0) _ dots ih hs hk

/-- A row whose products with all columns of the solution table are zero has zero entries. -/
theorem tail_null_all (Z T N i k : PTm n)
    (dots : Γ ⊢[PRAAx] dotsNull Z (integerTable (solutionTable T N) N N) N i) :
    Γ ⊢[PRAAx] tailNull Z i N k := by
  let P := tailNull (Syn.shift Z) (Syn.shift i) (Syn.shift N) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_tailNull, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using tail_base Z i N
  have dots' : P :: Γ.map Fm.shift ⊢[PRAAx] dotsNull (Syn.shift Z)
      (integerTable (solutionTable (Syn.shift T) (Syn.shift N)) (Syn.shift N) (Syn.shift N)) (Syn.shift N)
      (Syn.shift i) := by
    simpa only [Fm.shift, Syn.shift, subst_dotsNull, subst_integerTable, subst_solutionTable] using dots.shift.wk
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_tailNull, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      tail_next (Syn.shift Z) (Syn.shift T) (Syn.shift N) (Syn.shift i) (var 0) dots'
        (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (tail_formula (Syn.shift Z) (Syn.shift i) (Syn.shift N) (var 0)) h0 hs
  rw [tail_formula] at all
  ipra_elim all at k

/-! ## The buffer as a table with one row -/

/-- The cell program of `bufferTable`. -/
def bufferBody : PTm 3 := exponentCoefficient (fstT (var 2)) (sndT (var 2)) (var 1)

/-- The table with one row and the columns `0, …, H` whose cells are the coefficients of `X`. -/
def bufferTable (X H : PTm n) : PTm n := table bufferBody one (succ H) (pairT X H)

ipra_subst bufferTable [subst_table, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one]

theorem buffer_table_at (X H c : PTm n) (hc : Γ ⊢[PRAAx] lt c (succ H)) :
    Γ ⊢[PRAAx] cell (bufferTable X H) zero c ≐ exponentCoefficient X H c := by
  refine (table_lookup bufferBody one (succ H) (pairT X H) zero c (le_refl one) hc).eqTrans ?_
  simp only [bufferBody, subst_exponentCoefficient, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair X H, snd_pair X H, .eqRefl c] using [subst_exponentCoefficient]

private theorem pairing_term (X H V s c : PTm n) (hc : Γ ⊢[PRAAx] lt c (succ H)) :
    Γ ⊢[PRAAx] inst2 pairingBody c (pairingData X H V s) ≐
      inst2 scalarBody c (scalarData (bufferTable X H) V zero s) := by
  have value : Γ ⊢[PRAAx] pairingTerm X H V s c ≐ qmul (cell (bufferTable X H) zero c) (cell V c s) := by
    unfold pairingTerm
    exact qmul_congr (buffer_table_at X H c hc).eqSymm (.eqRefl _)
  exact (pairing_body_at X H V s c).eqTrans (value.eqTrans (scalar_body_at _ V zero s c).eqSymm)

/-- The pairing of a buffer with a column of `V` is the product of its one-row table with that
column. -/
theorem pairing_as_dot (X H V s : PTm n) :
    Γ ⊢[PRAAx] pairing X H V s ≐ scalarDot (bufferTable X H) V (succ H) zero s := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold termsEqual
  ipra_enter [hc] using [subst_pairingData, subst_scalarData, subst_bufferTable, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact pairing_term _ _ _ _ (var 0) hc

/-! ## The statement -/

/-- The coefficients of `X` at the pivot columns `Pv[s]`, `s < N`, are zero as Gaussian
rationals. -/
def pivotNull (X H Pv N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    recode (exponentCoefficient (Syn.shift X) (Syn.shift H) (entry (Syn.shift Pv) (var 0))) ≐ qzero)

ipra_subst pivotNull [subst_up_shift', subst_lt, subst_recode, subst_exponentCoefficient, subst_entry, subst_qzero]

private theorem pivot_dots (B T Pv N H X : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N (succ H))
    (ann : Γ ⊢[PRAAx] annihilated X H (integerTable (triangularInverse T Pv N (succ H)) (succ H) N) N) :
    Γ ⊢[PRAAx] dotsNull (rightMap (bufferTable X H) (selector Pv N (succ H)) one (succ H) N)
      (integerTable (solutionTable T N) N N) N zero := by
  unfold dotsNull
  ipra_enter [hj] with [sys, ann] using [subst_pivotSystem, subst_annihilated, subst_rightMap, subst_bufferTable,
    subst_selector, subst_integerTable, subst_triangularInverse, subst_solutionTable, subst_lt,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one]
  exact (inverse_dot _ _ _ _ _ _ one zero (var 0) sys (le_refl one) hj).eqSymm.eqTrans
    ((pairing_as_dot _ _ _ (var 0)).eqSymm.eqTrans (annihilated_at _ _ _ _ (var 0) ann hj))

private theorem pivot_null_at (B T Pv N H X s : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N (succ H))
    (ann : Γ ⊢[PRAAx] annihilated X H (integerTable (triangularInverse T Pv N (succ H)) (succ H) N) N)
    (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] recode (exponentCoefficient X H (entry Pv s)) ≐ qzero := by
  have below := pivot_below B T Pv N (succ H) s sys hs
  have tail := tail_null_all (rightMap (bufferTable X H) (selector Pv N (succ H)) one (succ H) N) T N zero N
    (pivot_dots B T Pv N H X sys ann)
  have entryZero := tail_null_at _ zero N N s tail hs (le_add_left N s)
  have read := (selection_cell (bufferTable X H) Pv N (succ H) one zero s (le_refl one) hs below).eqTrans
    (recode_congr (buffer_table_at X H (entry Pv s) below))
  exact (recode_eq _ (recode_canonical _)).eqSymm.eqTrans ((recode_congr read).eqSymm.eqTrans entryZero)

/-- A buffer that is annihilated by the triangular inverse of a pivot system has zero coefficients
at the pivot columns. -/
theorem pivot_null_of_annihilated (B T Pv N H X : PTm n) (sys : Γ ⊢[PRAAx] pivotSystem B T Pv N (succ H))
    (ann : Γ ⊢[PRAAx] annihilated X H (integerTable (triangularInverse T Pv N (succ H)) (succ H) N) N) :
    Γ ⊢[PRAAx] pivotNull X H Pv N := by
  unfold pivotNull
  ipra_enter [hs] with [sys, ann] using [subst_pivotSystem, subst_annihilated, subst_integerTable,
    subst_triangularInverse, subst_lt, ConciseIPRA.PTm.subst_succ]
  exact pivot_null_at _ _ _ _ _ _ (var 0) sys ann hs

/-! ## Uniqueness on the pivot columns -/

/-- Every buffer of the class whose coefficients at the pivot columns are zero is null. -/
def pivotUniqueness (H b Rc q M B R N Pv : PTm n) : Fm PTm n :=
  .all (semiClass (var 0) (Syn.shift H) (Syn.shift b) (Syn.shift Rc) (Syn.shift q) (Syn.shift M) (Syn.shift B)
      (Syn.shift R) (Syn.shift N) ⟶
    pivotNull (var 0) (Syn.shift H) (Syn.shift Pv) (Syn.shift N) ⟶ rowNull (var 0) (Syn.shift H))

ipra_subst pivotUniqueness [subst_up_shift', subst_semiClass, subst_pivotNull, subst_rowNull]

theorem pivot_uniqueness_at (H b Rc q M B R N Pv X : PTm n)
    (h : Γ ⊢[PRAAx] pivotUniqueness H b Rc q M B R N Pv)
    (member : Γ ⊢[PRAAx] semiClass X H b Rc q M B R N) (null : Γ ⊢[PRAAx] pivotNull X H Pv N) :
    Γ ⊢[PRAAx] rowNull X H := by
  ipra_elim h at X with [member, null] using [pivotUniqueness, subst_semiClass, subst_pivotNull, subst_rowNull]

/-- Uniqueness on the pivot columns of a pivot system gives uniqueness against its triangular
inverse. -/
theorem uniqueness_of_pivot_uniqueness (B' T Pv H b Rc q M B R N : PTm n)
    (sys : Γ ⊢[PRAAx] pivotSystem B' T Pv N (succ H))
    (h : Γ ⊢[PRAAx] pivotUniqueness H b Rc q M B R N Pv) :
    Γ ⊢[PRAAx] uniqueness H b Rc q M B R N (integerTable (triangularInverse T Pv N (succ H)) (succ H) N) := by
  unfold uniqueness
  ipra_enter [member, ann] with [sys, h] using [subst_pivotSystem, subst_pivotUniqueness, subst_semiClass,
    subst_annihilated, subst_rowNull, subst_integerTable, subst_triangularInverse, ConciseIPRA.PTm.subst_succ]
  exact pivot_uniqueness_at _ _ _ _ _ _ _ _ _ (var 0) h member
    (pivot_null_of_annihilated _ _ _ _ _ (var 0) sys ann)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiPivotNull
