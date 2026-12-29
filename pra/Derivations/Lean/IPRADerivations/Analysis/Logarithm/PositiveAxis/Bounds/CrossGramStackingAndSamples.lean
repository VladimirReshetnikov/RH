import IPRADerivations.Foundations.StackedRowBlockIndexing
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFillingGramTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramCompletion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialGram
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialTableBounds
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalDeterminantRemainder
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SingleQueryRootCapAndGramBridge
import IPRADerivations.Core.SpecializeTactic

/-! # Crossed Gram stacking, conjugation invariance, and solver-grid samples

Zero-`GRH` extraction and generalization to arbitrary arity `n` of:
- `TerminalSourceShortNorm.{classRows, stackedRows, stacked_row_at}`,
- `TerminalCrossStack`, `TerminalGramConjugation`, and `TerminalGramSide`,
- `TerminalCrossGram`, `TerminalCrossGrid`, and `TerminalCrossEntries.{gram, charge, entries, compare, allowance}`,
- `TerminalGramObservations`, `TerminalGramSamples`, and `TerminalGramProducer`.

Structured into two namespaces matching Waves 25–28:
1. `LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples`
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing
  (block_row_index_lt block_row_div_mod gram_amount_pos stage_base_allowance_le)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_entryDistances)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_den)
open GaussianExactMonicSampleSeparation (sourceRadius subst_sourceRadius)
open GaussianPolynomialDeterminant (subst_determinant)
open GaussianPolynomialDeterminantTerms (cell subst_cell tableShape subst_tableShape)
open GaussianPolynomialTableBounds (cost subst_cost both)
open GaussianPositiveRealArithmetic (sign subst_sign)
open GaussianRationalConjugation
  (point subst_point point_canonical point_congr point_one point_mul point_embed point_involution_canonical)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul canonical horner_canonical canonical_congr)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at scalar_dot_zero scalar_dot_succ scalar_dot_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (singleton singleton_lookup subst_singleton evaluate_congr subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalPolynomialBuffers (appendZero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianRationalVariableHornerBudget (subst_size)
open GaussianReciprocalHorner (qmul_one_right qadd_commutative qadd_zero_right)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant
  (scalarDet evaluatedTable evaluated_lookup subst_evaluatedTable scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantConjugation (determinant_conjugate)
open GaussianScalarListedDiagonal (listBody)
open GaussianScalarRectangularDeterminant (rectangular_product_lookup subst_rectangularProduct)
open RationalArgmin (rationalEq rationalLE eq_le transitive subst_rationalLE)
open RationalArithmetic (multiply order_of_representations subst_multiply)
open RationalDeterminantRemainder (coefficients quotient remainder)
open RationalGaussianEmbedding (embed rational_equal_of_embed subst_embed subst_scalarZero)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at subst_sampledValues)
open RationalMonicEmbeddingUniformResidual (rootRows root_row_at subst_rootRows)
open RationalMonicExactEmbeddingCap
  (polynomial residualNumerator subst_polynomial subst_residualNumerator stageBase stageDenominator)
open RationalPolynomialDeterminantTermsGaussianEmbedding
  (embeddedTable table_cell subst_embeddedTable)
open RationalPolynomialDot (value subst_value dot evaluation)
open RationalPolynomialGram (gram subst_gram lookup)
open RationalRepresentations (represents_multiply)
open RationalScalarPowerGaussianEmbedding (power rational_power_representation subst_power)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingValueRows (valueRows subst_valueRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion (side paired)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal
  (diagonalValue weighted_gram_diagonal_value)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardReal
  (weighted_gram_real_nonnegative)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard (auxiliaryColumns)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotOrder (determinantValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram (crossGram)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram
  (weightedGram weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

-- ============================================================================
-- Section 1: Block-stacked filling rows & conjugated polynomial stacking
-- ============================================================================

/-- The filling values in one class `p`, with its original Weyl coordinates. -/
def classRows (F X b N k p : PTm n) : PTm n := valueRows F (entry X p) b N k

ipra_subst classRows [subst_valueRows, subst_entry]

private def stackCell (F X b N k r j : PTm n) : PTm n :=
  cell (classRows F X b N k (quo r b)) (rem r b) j

ipra_subst stackCell [subst_cell, subst_classRows, subst_ap2]

private def stackBody : PTm 3 :=
  let data := var 2
  let tail := sndT data
  let dims := sndT tail
  stackCell (fstT data) (fstT tail) (fstT dims) (fstT (sndT dims)) (sndT (sndT dims)) (var 0) (var 1)

/-- Stack every class in consecutive filling-row blocks. -/
def stackedRows (F X c b N k : PTm n) : PTm n :=
  table stackBody (b * c) k (pairT F (pairT X (pairT b (pairT N k))))

ipra_subst stackedRows [subst_table, subst_pairT, PTm.subst_mul]

private theorem stack_at (F X c b N k r j : PTm n) (hr : Γ ⊢[PRAAx] lt r (b * c))
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b N k) r j ≐ stackCell F X b N k r j := by
  let D := pairT F (pairT X (pairT b (pairT N k)))
  have tail := snd_pair (Γ := Γ) F (pairT X (pairT b (pairT N k)))
  have dims := tail.sndE
  have widths := dims.sndE
  refine (table_lookup stackBody (b * c) k D r j hr hj).eqTrans ?_
  simp only [stackBody, subst_stackCell, Syn.subst_var, subst_fstT, subst_sndT, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (stackCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, tail.fstE, dims.fstE, widths.fstE, widths.sndE, .eqRefl r, .eqRefl j]
    using [subst_stackCell]

/-- An address `b * p + r` in the stacked table returns class `p` and filling row `r`. -/
theorem stacked_row_at (F X c b N k p r j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b N k) (b * p + r) j ≐ cell (classRows F X b N k p) r j := by
  refine (stack_at F X c b N k (b * p + r) j (block_row_index_lt b c p r hp hr) hj).eqTrans ?_
  have h := block_row_div_mod b p r hb hr
  have rows : Γ ⊢[PRAAx] classRows F X b N k (quo (b * p + r) b) ≐ classRows F X b N k p := by
    ipra_congr (classRows (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl F, .eqRefl X, .eqRefl b, .eqRefl N, .eqRefl k, h.andE₁] using [subst_classRows]
  exact cell_congr rows h.andE₂ (.eqRefl j)

def identity : PTm n := singleton (singleton qone)
def wrapBody : PTm 2 := singleton (entry (var 1) (var 0))
def wrap (X h : PTm n) := sequence wrapBody h X

def adjust (left : Bool) (q : PTm n) := if left then point q else q

def rowBody (left : Bool) : PTm 3 :=
  let x := var 2
  adjust left (value (cell (fstT x) (var 0) (var 1)) (fstT (sndT x)) (sndT (sndT x)))

def polyRows (left : Bool) (P d h k z : PTm n) := table (rowBody left) h k (pairT P (pairT d z))
def polyBlock (left : Bool) (P d h k z : PTm n) := wrap (polyRows left P d h k z) h
def polyStack (left : Bool) (P d h k z : PTm n) :=
  stackedRows identity (polyBlock left P d h k z) h one one k
def polyAdjoint (P d h k z : PTm n) :=
  weightedAdjoint unitWeight (polyStack true P d h k z) (one * h) k zero

ipra_subst identity [subst_singleton, GaussianRationalSyntheticDivision.subst_qone]
ipra_subst wrap [subst_sequence]
ipra_subst polyRows [subst_table]
ipra_subst polyBlock [subst_wrap, subst_polyRows]
ipra_subst polyStack [subst_stackedRows, subst_identity, subst_polyBlock]
ipra_subst polyAdjoint [subst_weightedAdjoint, subst_polyStack]

theorem wrap_at (X h t : PTm n) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] entry (entry (wrap X h) t) zero ≐ entry X t := by
  have read : Γ ⊢[PRAAx] entry (wrap X h) t ≐ singleton (entry X t) := by
    simpa only [wrap, wrapBody, inst2, subst_singleton, subst_entry, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] using sequence_decode (x := X) wrapBody ht
  exact (entry_congr read (.eqRefl _)).eqTrans (singleton_lookup _)

private theorem left_one (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul qone x ≐ x :=
  (qmul_commutative _ _).eqTrans (qmul_one_right _ hx)

theorem unwrap (X h k t j : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j k)
    (hx : Γ ⊢[PRAAx] canonical (cell X t j)) :
    Γ ⊢[PRAAx] cell (stackedRows identity (wrap X h) h one one k) t j ≐ cell X t j := by
  have unitQ : Γ ⊢[PRAAx] cell identity zero zero ≐ qone :=
    (entry_congr (singleton_lookup _) (.eqRefl _)).eqTrans (singleton_lookup _)
  have row := stacked_row_at identity (wrap X h) h one one k t zero j (le_refl one) ht (le_refl one) hj
  refine (cell_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)).eqTrans (row.eqTrans ?_)
  refine (right_map_cell identity (entry (wrap X h) t) one one k zero j (le_refl one) hj).eqTrans
    ((scalar_dot_succ _ _ zero _ _).eqTrans ?_)
  have read := entry_congr (wrap_at X h t ht) (.eqRefl j)
  exact (qadd_congr (scalar_dot_zero _ _ _ _) ((qmul_congr unitQ read).eqTrans (left_one _ hx))).eqTrans
    ((qadd_commutative _ _).eqTrans (qadd_zero_right _ hx))

theorem subst_adjust (left : Bool) {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (adjust left q) = adjust left (Syn.subst σ q) := by
  cases left
  · rfl
  · exact subst_point _ _

theorem at_row (left : Bool) (P d h k z t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (polyRows left P d h k z) t j ≐ adjust left (value (cell P t j) d z) := by
  refine (table_lookup (rowBody left) h k (pairT P (pairT d z)) t j ht hj).eqTrans ?_
  have p := snd_pair (Γ := Γ) P (pairT d z)
  ipra_congr (adjust left (value (cell (var 0) (var 1) (var 2)) (var 3) (var 4)) : PTm 5)
    with [fst_pair P (pairT d z), .eqRefl t, .eqRefl j, p.fstE, p.sndE]
    using [rowBody, subst_adjust, subst_value, subst_cell]

theorem at_stack (left : Bool) (P d h k z t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (polyStack left P d h k z) t j ≐ adjust left (value (cell P t j) d z) := by
  have row := at_row left P d h k z t j ht hj
  refine (unwrap (polyRows left P d h k z) h k t j ht hj (canonical_congr row ?_)).eqTrans row
  cases left
  · exact horner_canonical _ _ _
  · exact point_canonical _

theorem at_adjoint (P d h k z i t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] cell (polyAdjoint P d h k z) i t ≐ value (cell P t i) d z := by
  have active := lt_congr (.eqRefl _) (one_mul h).eqSymm ht
  refine (weighted_adjoint_at unitWeight (polyStack true P d h k z) _ _ zero hi active).eqTrans ?_
  have canon : Γ ⊢[PRAAx] canonical (value (cell P t i) d z) := horner_canonical _ _ _
  have r := (point_congr (at_stack true P d h k z t i ht hi)).eqTrans (point_involution_canonical _ canon)
  have scale : Γ ⊢[PRAAx] naturalPoint (inst2 unitWeight t zero) ≐ qone := by
    simp only [inst2, PTm.subst_zero, PTm.subst_succ]
    exact natural_point_one
  exact (qmul_congr scale r).eqTrans (left_one _ canon)

-- ============================================================================
-- Section 2: Conjugation invariance of unit-weight Gram matrices & `side`
-- ============================================================================

def agreesRow (left : Bool) (A B k t : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  cell (Syn.shift A) (Syn.shift t) (var 0) ≐ adjust left (cell (Syn.shift B) (Syn.shift t) (var 0)))

def agrees (left : Bool) (A B b k : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  agreesRow left (Syn.shift A) (Syn.shift B) (Syn.shift k) (var 0))

ipra_subst agreesRow [Syn.subst_shift, Syn.shift_subst, subst_adjust]
ipra_subst agrees [Syn.subst_shift, Syn.shift_subst]

theorem agrees_read (left : Bool) (A B b k t i : PTm n) (e : Γ ⊢[PRAAx] agrees left A B b k)
    (ht : Γ ⊢[PRAAx] lt t b) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell A t i ≐ adjust left (cell B t i) := by
  ipra_specialize e at t as h with [ht] using [agrees]
  ipra_elim h at i with [hi] using [agreesRow, subst_adjust]

theorem adjust_embed (left : Bool) (a : PTm n) : Γ ⊢[PRAAx] adjust left (embed a) ≐ embed a := by
  cases left
  · exact .eqRefl _
  · exact point_embed _

theorem adjust_mul (left : Bool) {x y a b : PTm n} (h : Γ ⊢[PRAAx] x ≐ adjust left a)
    (k : Γ ⊢[PRAAx] y ≐ adjust left b) : Γ ⊢[PRAAx] qmul x y ≐ adjust left (qmul a b) := by
  cases left
  · exact qmul_congr h k
  · exact (qmul_congr h k).eqTrans (point_mul a b).eqSymm

theorem adjust_congr (left : Bool) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] adjust left x ≐ adjust left y := by
  cases left
  · exact e
  · exact point_congr e

theorem adjust_conjugate (left : Bool) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ adjust left y) :
    Γ ⊢[PRAAx] point x ≐ adjust left (point y) := by
  cases left <;> exact point_congr e

theorem weightedAdjoint_conjugate (left : Bool) (A B b k m i t : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hm : Γ ⊢[PRAAx] le m k)
    (hi : Γ ⊢[PRAAx] lt i m) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] cell (weightedAdjoint unitWeight A b m zero) i t ≐
      adjust left (cell (weightedAdjoint unitWeight B b m zero) i t) := by
  have eq := agrees_read left A B b k t i e ht (le_trans hi hm)
  have self : Γ ⊢[PRAAx] naturalPoint (inst2 unitWeight t zero) ≐
      adjust left (naturalPoint (inst2 unitWeight t zero)) := by
    simp only [inst2, PTm.subst_succ, PTm.subst_zero]
    cases left
    · exact .eqRefl _
    · exact natural_point_one.eqTrans (point_one.eqSymm.eqTrans (point_congr natural_point_one.eqSymm))
  have x := weighted_adjoint_at unitWeight A b m zero hi ht
  have y := weighted_adjoint_at unitWeight B b m zero hi ht
  exact x.eqTrans ((adjust_mul left self (adjust_conjugate left eq)).eqTrans (adjust_congr left y.eqSymm))

private def adjBody (left : Bool) := if left then pointBody scalarBody else scalarBody

private theorem adjBody_at (left : Bool) (t y : PTm n) :
    inst2 (adjBody left) t y = adjust left (inst2 scalarBody t y) := by
  cases left
  · rfl
  · exact point_body_at _ _ _

private theorem adjBody_sum (left : Bool) (b y : PTm n) :
    Γ ⊢[PRAAx] gsum (adjBody left) b y ≐ adjust left (gsum scalarBody b y) := by
  cases left
  · exact .eqRefl _
  · exact (point_sum _ _ _).eqSymm

theorem weightedGram_conjugate (left : Bool) (A B b k m i j : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hm : Γ ⊢[PRAAx] le m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (weightedGram unitWeight A b m zero) i j ≐
      adjust left (cell (weightedGram unitWeight B b m zero) i j) := by
  let X := weightedAdjoint unitWeight A b m zero
  let Y := weightedAdjoint unitWeight B b m zero
  have eq := right_map_cell Y B m b m i j hi hj
  refine (right_map_cell X A m b m i j hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded scalarBody (adjBody left) b (scalarData X A i j) (scalarData Y B i j) ?_).eqTrans
      ((adjBody_sum left b _).eqTrans (adjust_congr left eq.eqSymm)))
  · dsimp only [X, Y]
    ipra_enter [ht] with [e, hm, hi, hj] using [subst_agrees]
    ipra_scope t sh Δ shifting [A, B, b, k, m, i, j]
    have h := weightedAdjoint_conjugate left A' B' b' k' m' i' t e hm hi ht
    have g := agrees_read left A' B' b' k' t j' e ht (le_trans hj hm)
    rw [adjBody_at]
    exact (scalar_body_at _ _ _ _ _).eqTrans ((adjust_mul left h g).eqTrans
      (adjust_congr left (scalar_body_at _ _ _ _ _).eqSymm))

theorem weightedGram_det_conjugate (left : Bool) (A B b k r : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] scalarDet (weightedGram unitWeight A b r zero) r ≐
      adjust left (scalarDet (weightedGram unitWeight B b r zero) r) := by
  cases left
  · apply scalar_det_congr
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] with [e, hr]
    exact value_equal_of_code (weightedGram_conjugate false _ _ _ _ _ _ _ e hr hi hj)
  · apply Prf.eqSymm
    apply determinant_conjugate
    change Γ ⊢[PRAAx] agrees true (weightedGram unitWeight A b r zero)
      (weightedGram unitWeight B b r zero) r r
    unfold agrees agreesRow
    ipra_enter [hi, hj] with [e, hr]
    exact weightedGram_conjugate true _ _ _ _ _ _ _ e hr hi hj

theorem determinantValue_conjugate_eq (left : Bool) (A B b k r : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] rationalEq (determinantValue unitWeight A b r zero)
      (determinantValue unitWeight B b r zero) := by
  have a := (weighted_gram_real_nonnegative unitWeight A b r zero hb).andE₁
  have d := (weighted_gram_real_nonnegative unitWeight B b r zero hb).andE₁
  exact rational_equal_of_embed _ _ (a.eqSymm.eqTrans ((weightedGram_det_conjugate left A B b k r e hr).eqTrans
    ((adjust_congr left d).eqTrans (adjust_embed left _))))

theorem diagonalValue_conjugate_eq (left : Bool) (A B b k j : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (diagonalValue unitWeight A b zero j)
      (diagonalValue unitWeight B b zero j) := by
  have a := weighted_gram_diagonal_value unitWeight A b k zero j hj
  have d := weighted_gram_diagonal_value unitWeight B b k zero j hj
  exact rational_equal_of_embed _ _ (a.eqSymm.eqTrans
    ((weightedGram_conjugate left A B b k k j j e (le_refl k) hj hj).eqTrans
      ((adjust_congr left d).eqTrans (adjust_embed left _))))

theorem side_transfer_conjugate (left : Bool) (A B b k r L M : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le r k) (h : Γ ⊢[PRAAx] side unitWeight B b k r zero L M) :
    Γ ⊢[PRAAx] side unitWeight A b k r zero L M := by
  refine .andI (transitive (eq_le (determinantValue_conjugate_eq left A B b k r e hb hr)) h.andE₁) ?_
  have aux := h.andE₂
  unfold auxiliaryColumns
  ipra_enter [hj, hs] with [e, aux]
  ipra_scope j sh Δ shifting [A, B, b, k]
  ipra_specialize aux at j as bound with [hj, hs] using [auxiliaryColumns]
  exact transitive (eq_le (diagonalValue_conjugate_eq left A' B' b' k' j e hj)) bound

-- ============================================================================
-- Section 3: Exact polynomial-matrix cross-Gram & zero-error solver grid
-- ============================================================================

theorem crossGram_at_dot (P Q d h k i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (dot P Q d i j h) (d + d) z ≐
      scalarDot (polyAdjoint P d h k z) (polyStack false Q d h k z) h i j := by
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hi, hj] using [subst_polyStack, subst_polyAdjoint]
  exact .andI (at_adjoint _ _ _ _ _ _ _ hi ht) (at_stack false _ _ _ _ _ _ _ ht hj)

theorem crossGram_entry (P Q d h k i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (gram P Q d h k) k (d + d)) k z) i j ≐
      cell (crossGram unitWeight (polyStack true P d h k z) (polyStack false Q d h k z) (one * h) k zero) i j := by
  have x := crossGram_at_dot P Q d h k i j z hi hj
  refine (evaluated_lookup _ _ _ _ _ hi hj).eqTrans
    ((evaluate_congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans ?_)
  refine (RationalPolynomialDot.congr (d := d + d) (z := z) (lookup P Q d h k i j hi hj)).eqTrans ?_
  exact x.eqTrans ((scalar_dot_congr (.eqRefl _) (.eqRefl _) (one_mul h).eqSymm (.eqRefl _)
    (.eqRefl _)).eqTrans (rectangular_product_lookup _ _ _ _ _ _ hi hj).eqSymm)

def gridRow (P Q d h k z : PTm n) :=
  pairT identity (pairT (polyBlock true P d h k z) (polyBlock false Q d h k z))

def gridBody : PTm 2 :=
  let x := var 1
  let v := fstT x
  let a := fstT v
  let b := sndT v
  gridRow (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT x)) (entry (sndT (sndT x)) (var 0))

def gridTable (P Q d h k X m : PTm n) :=
  sequence gridBody m (pairT (pairT (pairT P Q) (pairT d h)) (pairT k X))

ipra_subst gridRow [subst_identity, subst_polyBlock]
ipra_subst gridTable [subst_sequence]

theorem grid_read (P Q d h k X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (gridTable P Q d h k X m) i ≐ gridRow P Q d h k (entry X i) := by
  let a := pairT (pairT P Q) (pairT d h)
  have left := fst_pair (Γ := Γ) a (pairT k X)
  have right := snd_pair (Γ := Γ) a (pairT k X)
  refine (sequence_decode (x := pairT a (pairT k X)) gridBody hi).eqTrans ?_
  ipra_congr (gridRow (var 0) (var 1) (var 2) (var 3) (var 4) (entry (var 5) (var 6)) : PTm 7)
    with [left.fstE.fstE, left.fstE.sndE, left.sndE.fstE, left.sndE.sndE,
      right.fstE, right.sndE, .eqRefl i] using [gridBody, inst2, subst_gridRow, subst_entry]

def gridProduct (F A B h k : PTm n) :=
  crossGram unitWeight (stackedRows F A h one one k) (stackedRows F B h one one k) (one * h) k zero

ipra_subst gridProduct [crossGram, subst_rectangularProduct, subst_weightedAdjoint, subst_stackedRows]

def stackedCrossGram (T c b N k i : PTm n) :=
  let u := entry T i
  let X := stackedRows (fstT u) (fstT (sndT u)) c b N k
  let Y := stackedRows (fstT u) (sndT (sndT u)) c b N k
  crossGram unitWeight X Y (b * c) k zero

def stackedCrossTerm (T c b N k i : PTm n) :=
  scalarDet (stackedCrossGram T c b N k i) k

def entryCharge (F m A k d E : PTm n) :=
  RationalDeterminantRemainder.error F m A k d (E + cost A k (sourceRadius (polynomial F m))) E

def entryTests (T c b N k m A X E t : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶
    entryDistances (evaluatedTable (Syn.shift A) (Syn.shift k) (entry (Syn.shift X) (var 0)))
      (stackedCrossGram (Syn.shift T) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
      (Syn.shift k) (Syn.shift E) (unit (Syn.shift t)))

def observations (T c b N k m Y t K : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ distanceBounded (inst2 listBody (var 0) (Syn.shift Y))
    (stackedCrossTerm (Syn.shift T) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
    (Syn.shift K) (unit (Syn.shift t)))

ipra_subst coefficients [GaussianPolynomialMonicCompanion.subst_values,
  RationalMonicVandermondeResidual.subst_coefficientRows, subst_embed, subst_scalarZero]
ipra_subst quotient [subst_reducedQuotient, subst_determinant, subst_polynomial]
ipra_subst remainder [subst_reducedRemainder, subst_determinant, subst_polynomial]
ipra_subst entryCharge [RationalDeterminantRemainder.error, RationalDeterminantRemainder.residual,
  subst_residualNumerator, subst_size, subst_quotient, Foundations.SequenceComposition.subst_length,
  GaussianCharacteristicSensitivity.subst_sensitivity, subst_cost, subst_sourceRadius, subst_polynomial]

theorem grid_exact_matrix (P Q d h k X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] stackedCrossGram (gridTable P Q d h k X m) h one one k i ≐
      gridProduct identity (polyBlock true P d h k (entry X i)) (polyBlock false Q d h k (entry X i)) h k := by
  have packed := grid_read P Q d h k X m i hi
  unfold gridRow at packed
  let u := entry (gridTable P Q d h k X m) i
  change Γ ⊢[PRAAx] gridProduct (fstT u) (fstT (sndT u)) (sndT (sndT u)) h k ≐ _
  ipra_congr (gridProduct (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [packed.fstE, packed.sndE.fstE, packed.sndE.sndE, .eqRefl h, .eqRefl k] using [subst_gridProduct]

theorem grid_exact_distances (P Q d h k z A t : PTm n)
    (ha : Γ ⊢[PRAAx] A ≐ gridProduct identity (polyBlock true P d h k z) (polyBlock false Q d h k z) h k) :
    Γ ⊢[PRAAx] entryDistances (evaluatedTable (embeddedTable (gram P Q d h k) k (d + d)) k z)
      A k zero (unit t) := by
  unfold entryDistances rowDistances
  ipra_enter [hi, hj] with [ha] using [subst_gridProduct, subst_polyBlock, subst_identity,
    subst_gram, subst_embeddedTable, subst_evaluatedTable, subst_unit]
  ipra_scope [i, j] sh Δ shifting [P, Q, d, h, k, z, t]
  have eq := (crossGram_entry P' Q' d' h' k' i j z' hi hj).eqTrans
    (cell_congr ha.eqSymm (.eqRefl _) (.eqRefl _))
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) (distance_refl_zero _ _ (unit_positive t'))

theorem grid_comparisons (P Q d h k X m t : PTm n) :
    Γ ⊢[PRAAx] entryTests (gridTable P Q d h k X m) h one one k m
      (embeddedTable (gram P Q d h k) k (d + d)) X zero t := by
  unfold entryTests
  ipra_enter [hi] using [subst_gridTable, subst_gram, subst_embeddedTable]
  ipra_scope i sh Δ shifting [P, Q, d, h, k, X, m, t]
  exact grid_exact_distances _ _ _ _ _ _ _ _ (grid_exact_matrix P' Q' d' h' k' X' m' i hi)

theorem compare_entries (F G m A k d X D T c b N E t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (rem : Γ ⊢[PRAAx] coefficients G m ≐ remainder F m A k d)
    (ht : Γ ⊢[PRAAx] le (unit t) D)
    (roots : Γ ⊢[PRAAx] rootRows F m X (sourceRadius (polynomial F m)) (residualNumerator F m) D)
    (h : Γ ⊢[PRAAx] entryTests T c b N k m A X E t) :
    Γ ⊢[PRAAx] observations T c b N k m (sampledValues G m X) t (entryCharge F m A k d E) := by
  unfold observations
  ipra_enter [hi] with [hm, shape, rem, ht, roots] using [subst_unit, subst_sampledValues,
    subst_entryCharge, subst_tableShape, subst_coefficients, subst_remainder, subst_rootRows,
    subst_sourceRadius, subst_polynomial, subst_residualNumerator]
  ipra_scope i sh Δ shifting [F, G, m, A, k, d, X, t, E]
  have row := root_row_at _ _ _ _ _ _ _ roots hi
  have small := h.allOpen.wk.impE hi
  have cap := both _ _ _ _ _ _ _ row.andE₁ small
  simp only [inst2, listBody, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact distance_congr (sampled_value_at G' m' X' i hi).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (RationalDeterminantRemainder.compare F' G' m' A' k' d' _ t' _ _ E' hm shape rem row.andE₁
      (bounded_radius_mono_den (unit_positive _) ht row.andE₂) cap.andE₁ cap.andE₂ small)

theorem stage_allowance (F G P Q m U V K t : PTm n) :
    Γ ⊢[PRAAx] le (unit t) (stageDenominator F G P Q m U V K t) :=
  stage_base_allowance_le (stageBase F G P Q m U V K) (unit t)
    (show Γ ⊢[PRAAx] le one (stageBase F G P Q m U V K) from Order.succ_le_succ (zero_le _))

-- ============================================================================
-- Section 4: Paired Gram side tests, price ratios, and factor bounding
-- ============================================================================

def gramPair (T h b N k r L M i : PTm n) :=
  let z := entry T i
  let B := stackedRows (fstT z) (fstT (sndT z)) h b N k
  let C := stackedRows (fstT z) (sndT (sndT z)) h b N k
  side unitWeight B (b * h) k r zero L M ⋏ side unitWeight C (b * h) k r zero L M

def gramSideTests (T h b N k m r L M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    gramPair (Syn.shift T) (Syn.shift h) (Syn.shift b) (Syn.shift N) (Syn.shift k)
      (Syn.shift r) (Syn.shift L) (Syn.shift M) (var 0))

def gramPrice (k r L M U V : PTm n) :=
  rationalLE (multiply L (power M (monus k r))) (normalize (ZT.ofNat U) V)

ipra_subst gramPrice

private theorem metric_chain_estimate (x y U V K D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded x y K D)
    (cap : Γ ⊢[PRAAx] bounded y U V) :
    Γ ⊢[PRAAx] bounded x (U * D + K * V) (V * D) := by
  ipra_metric_chain [near, cap]

theorem gramFactors_of_observations (T h b N k m r L M U V Y t K : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (pay : Γ ⊢[PRAAx] gramPrice k r L M U V)
    (rows : Γ ⊢[PRAAx] gramSideTests T h b N k m r L M)
    (near : Γ ⊢[PRAAx] observations T h b N k m Y t K) :
    Γ ⊢[PRAAx] factorsBounded listBody m Y (U * unit t + K * V) (V * unit t) := by
  unfold factorsBounded
  ipra_enter [hi] with [hh, hb, hr, hs, hv, pay] using [subst_gramPrice, subst_sign, subst_unit]
  ipra_scope i sh Δ shifting [T, h, b, N, k, m, r, L, M, U, V, t]
  have row := rows.allOpen.wk.impE hi
  let u := entry T' i
  let B := stackedRows (fstT u) (fstT (sndT u)) h' b' N' k'
  let C := stackedRows (fstT u) (sndT (sndT u)) h' b' N' k'
  exact metric_chain_estimate _ (stackedCrossTerm T' h' b' N' k' i) U' V' _ (unit t') hv
    (unit_positive t') (near.allOpen.wk.impE hi)
    (paired unitWeight B C (b' * h') k' r' zero L' M' U' V'
      (Common.one_le_mul _ _ hb hh) hr hs hv row.andE₁ row.andE₂ pay)

def gramRatio (A B : PTm n) := normalize (ZT.ofNat A) B

theorem gramPrice_of_ratios (k r A B C E : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] gramPrice k r (gramRatio A B) (gramRatio C E)
      (A * pw C (monus k r)) (B * pw E (monus k r)) := by
  let u := monus k r
  have h := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat A) B hb)
    (rational_power_representation (gramRatio C E) C E u (normalize_preserves_value _ _ he))
  have pos := gram_amount_pos B E k r hb he
  refine order_of_representations _ _ _ _ _ _ h (normalize_preserves_value _ _ pos) pos pos ?_
  ipra_zle sl (le_refl r)

#print axioms stacked_row_at
#print axioms wrap_at
#print axioms unwrap
#print axioms subst_adjust
#print axioms at_row
#print axioms at_stack
#print axioms at_adjoint
#print axioms agrees_read
#print axioms adjust_embed
#print axioms adjust_mul
#print axioms adjust_congr
#print axioms adjust_conjugate
#print axioms weightedAdjoint_conjugate
#print axioms weightedGram_conjugate
#print axioms weightedGram_det_conjugate
#print axioms determinantValue_conjugate_eq
#print axioms diagonalValue_conjugate_eq
#print axioms side_transfer_conjugate
#print axioms crossGram_at_dot
#print axioms crossGram_entry
#print axioms grid_read
#print axioms grid_exact_matrix
#print axioms grid_exact_distances
#print axioms grid_comparisons
#print axioms compare_entries
#print axioms stage_allowance
#print axioms gramFactors_of_observations
#print axioms gramPrice_of_ratios

end LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples

-- ============================================================================
-- Section 5: Cross-Gram sample aggregation methods on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CrossGramStackingAndSamples
  (entryCharge gramPrice gramPrice_of_ratios gramRatio gramSideTests gramFactors_of_observations
   gridTable grid_comparisons compare_entries stage_allowance)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds (samples)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic (sign)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalL1 (nonnegative_of_representation)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (GramRates toGramRates)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize_preserves_value)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal (sampledValues)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (polynomial stageDenominator stage_payments actual_root_rows)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDeterminantTermsGaussianEmbedding
  (embeddedTable embedded_shape)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready reduced)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (gram_amount_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

def gramTable : PTm n := embeddedTable a.pairing a.columnCount (a.entryDegree + a.entryDegree)

def gramCost : PTm n :=
  entryCharge a.F a.degree a.gramTable a.columnCount (a.entryDegree + a.entryDegree) zero

def gramRoots (W U V : PTm n) : PTm n :=
  let t := a.clock a.D U V a.gramCost
  let D := stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost t
  _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds.samples (polynomial a.F a.degree) a.degree D

def gramSamples (W U V : PTm n) : PTm n :=
  gridTable a.left a.right a.entryDegree a.rowCount a.columnCount (a.gramRoots W U V) a.degree

def gramTests (r W L M U V : PTm n) : Fm PTm n :=
  gramSideTests (a.gramSamples W U V) a.rowCount one one a.columnCount a.degree r L M

def gramRateTests (r W : PTm n) (z : GramRates n) : Fm PTm n :=
  a.gramTests r W (gramRatio z.selectedNum z.selectedDen) (gramRatio z.shortNum z.shortDen)
    (z.gramNum a.columnCount r) (z.gramDen a.columnCount r)

/-- Aggregate paired Gram side tests on the monic solver's own sample grid. -/
theorem aggregate (r W L M U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hs : Γ ⊢[PRAAx] sign M)
    (hv : Γ ⊢[PRAAx] le one V) (sep : Γ ⊢[PRAAx] a.separable W)
    (pay : Γ ⊢[PRAAx] gramPrice a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] a.gramTests r W L M U V) :
    Γ ⊢[PRAAx] a.normBound a.D U V := by
  let t := a.clock a.D U V a.gramCost
  let P := a.companion W
  let Q := appendZero (a.vector W)
  have p := stage_payments (Γ := Γ) a.F a.D P Q a.degree U V a.gramCost t
  have e := grid_comparisons (Γ := Γ) a.left a.right a.entryDegree a.rowCount a.columnCount
    (a.gramRoots W U V) a.degree t
  have close := compare_entries a.F a.D a.degree a.gramTable a.columnCount
    (a.entryDegree + a.entryDegree) (a.gramRoots W U V) _ (a.gramSamples W U V) a.rowCount one one zero t
    hm (embedded_shape a.pairing a.columnCount (a.entryDegree + a.entryDegree))
    (reduced a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm)
    (stage_allowance a.F a.D P Q a.degree U V a.gramCost t)
    (actual_root_rows a.F a.degree (stageDenominator a.F a.D P Q a.degree U V a.gramCost t) hm p.andE₁) e
  let Y := sampledValues a.D a.degree (a.gramRoots W U V)
  have h := gramFactors_of_observations (a.gramSamples W U V) a.rowCount one one a.columnCount
    a.degree r L M U V Y t a.gramCost hh (le_refl _) hr hs hv pay rows close
  exact a.estimated a.D W U V a.gramCost hm
    (ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm).andE₂.andE₂ hv sep h

/-- Deduce `a.gramNormBound r z` from `a.gramRateTests r W z` and `z.positive`. -/
theorem gramNormBound_of_tests (r W : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (rows : Γ ⊢[PRAAx] a.gramRateTests r W z) :
    Γ ⊢[PRAAx] a.gramNormBound r z := by
  have hb := pos.andE₁
  have he := pos.andE₂.andE₁
  have hv := gram_amount_pos z.selectedDen z.shortDen a.columnCount r hb he
  have hs := nonnegative_of_representation (gramRatio z.shortNum z.shortDen) _ _ he
    (normalize_preserves_value (ZT.ofNat z.shortNum) z.shortDen he)
  exact a.aggregate r W (gramRatio z.selectedNum z.selectedDen) (gramRatio z.shortNum z.shortDen)
    (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) hm hh hr hs hv sep
    (gramPrice_of_ratios a.columnCount r z.selectedNum z.selectedDen z.shortNum z.shortDen hb he) rows

/-- Deduce all three factor `norms` from paired Gram side tests and gamma/volume samples. -/
theorem norms_of_gram_samples (r W K_G K_Z : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (rows : Γ ⊢[PRAAx] a.gramRateTests r W z)
    (hG : Γ ⊢[PRAAx] a.samples a.G W z.gammaNum z.gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W z.volumeNum z.volumeDen K_Z) :
    Γ ⊢[PRAAx] a.norms r z :=
  .andI (a.gramNormBound_of_tests r W z hm hh hr pos sep rows)
    (.andI
      (a.estimated a.G W z.gammaNum z.gammaDen K_G hm
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.shaped _ _) pos.andE₂.andE₂.andE₁ sep hG)
      (a.estimated a.Z W z.volumeNum z.volumeDen K_Z hm
        (_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.shaped _ _) pos.andE₂.andE₂.andE₂ sep hZ))

/-- Deduce `signedArchimedean` for `a.q r` directly from paired Gram side tests and samples. -/
theorem signedArchimedean_of_gram_samples (r S D : PTm n) (b : HeightBudget n)
    (W K_G K_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (rows : Γ ⊢[PRAAx] a.gramRateTests r W (toGramRates b D (a.auxiliary r)))
    (hG : Γ ⊢[PRAAx] a.samples a.G W (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z) :
    Γ ⊢[PRAAx] signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) :=
  a.signedArchimedean_of_norms r S D b hm hD
    (a.norms_of_gram_samples r W K_G K_Z (toGramRates b D (a.auxiliary r)) hm hh hr
      (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD)
      sep rows hG hZ)

/-- Deduce `logBound` for `a.q r` directly from paired Gram side tests and samples. -/
theorem log_of_gram_samples (r P D : PTm n) (b : HeightBudget n)
    (W K_G K_Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.nonzero (a.q r))
    (sep : Γ ⊢[PRAAx] a.separable W)
    (rows : Γ ⊢[PRAAx] a.gramRateTests r W (toGramRates b D (a.auxiliary r)))
    (hG : Γ ⊢[PRAAx] a.samples a.G W (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.log_of_norms r P D b hm hD nz
    (a.norms_of_gram_samples r W K_G K_Z (toGramRates b D (a.auxiliary r)) hm hh hr
      (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD)
      sep rows hG hZ)

#print axioms aggregate
#print axioms gramNormBound_of_tests
#print axioms norms_of_gram_samples
#print axioms signedArchimedean_of_gram_samples
#print axioms log_of_gram_samples

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
