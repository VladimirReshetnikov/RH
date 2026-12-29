import IPRADerivations.Foundations.ColumnHadamardCapBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.PowerRootReductionAndLowerFloors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramHadamard
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.RewriteTactics

/-! # Polynomial table column caps, Hadamard `side` bounds, and strict remainder pricing

Zero-`GRH` extraction and generalization to arbitrary arity `n` of:
- `TerminalCrossColumn`, `TerminalCrossPairBounds`,
- `TerminalCrossCoefficient`, `TerminalCrossReduced`, and `TerminalCrossStrict`,
connected via `RowGramHadamard.weighted_gram_hadamard` directly to
`CorrectedGramData.{gramRateTests, gramNormBound, norms, log_of_coeffTests_and_floors}`.

Structured into two namespaces matching Waves 25–30:
1. `LeanProofs.IPRA.Analysis.PolynomialTableHadamardBounds`
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.PolynomialTableHadamardBounds

open_ipra
open LeanProofs.IPRA.Foundations.ColumnHadamardCapBudgets
  (column_cap_cleared_le hadamard_power_cleared_le sq_mul_one_pos sq_pos sq_pow_pos)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CrossGramStackingAndSamples
  (at_stack gramPair gramRatio gramSideTests gridRow gridTable grid_read identity
   polyBlock polyStack stackedRows subst_identity subst_polyBlock subst_stackedRows)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianExactMonicSampleSeparation (sourceRadius)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_bound)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qnormSq_canonical squaredTolerance subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalVariableHornerBudget
  (size denominator size_prefix denominator_positive subst_size subst_denominator)
open GaussianScalarColumnSelection (cell_congr)
open PowerRootReductionAndLowerFloors
  (powerCellSmall strictAllowance strictCell strictCost_budget strict_affordable
   subst_powerCellSmall subst_strictAllowance subst_strictCell)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalArithmetic (multiply order_of_representations)
open RationalFiniteSum (sum_monotone sum_well_formed termwiseLE)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalNormalForm (normalize_well_formed)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients)
open RationalRepresentations (represents_multiply)
open RationalScalarPowerGaussianEmbedding (power rational_power_representation)
open RationalSumConstants (constantBody multiply_one_right sum_constant term_constant)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion (side)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal
  (diagonalValue normBody norm_body_at subst_diagonalValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamard (weighted_gram_hadamard)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardSchedule (columnCaps)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard (auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

-- ============================================================================
-- Section 1: Column squared-norm caps & Hadamard `side` derivation
-- ============================================================================

/-- Uniform entry bound `A/B` on column `i` of polynomial table `P` evaluated at `z`. -/
def polyEntries (P d h i z A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶ bounded
    (value (cell (Syn.shift P) (var 0) (Syn.shift i)) (Syn.shift d) (Syn.shift z))
    (Syn.shift A) (Syn.shift B))

/-- Split column entry bounds: `A/B` for `i < r` and `C/D` for `r ≤ i < k`. -/
def polyColumns (P d h k r z A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶ polyEntries (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift z) (Syn.shift A) (Syn.shift B)) ⋏
     (le (Syn.shift r) (var 0) ⟶ polyEntries (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift z) (Syn.shift C) (Syn.shift D))))

/-- Split column entry bounds for both tables `P` and `Q` across all `m` roots in `X`. -/
def polySamples (P Q d h k r X m A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶
    (polyColumns (Syn.shift P) (Syn.shift d) (Syn.shift h) (Syn.shift k) (Syn.shift r)
      (entry (Syn.shift X) (var 0)) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D) ⋏
     polyColumns (Syn.shift Q) (Syn.shift d) (Syn.shift h) (Syn.shift k) (Syn.shift r)
      (entry (Syn.shift X) (var 0)) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D)))

ipra_subst polyEntries [subst_lt, subst_bounded, subst_value, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst polyColumns [subst_lt, subst_le, subst_polyEntries, Syn.subst_shift, Syn.shift_subst]
ipra_subst polySamples [subst_lt, subst_polyColumns, Syn.subst_shift, Syn.shift_subst]

theorem normBody_term_le (X i t A B : PTm n) (h : Γ ⊢[PRAAx] bounded (cell X t i) A B) :
    Γ ⊢[PRAAx] rationalLE (inst2 (normBody unitWeight) t (pairT X (pairT zero (pairT i i))))
      (squaredTolerance A B) := by
  have val := norm_body_at (Γ := Γ) unitWeight X zero i t
  simp only [inst2, PTm.subst_succ, PTm.subst_zero] at val
  have eq := val.eqTrans ((multiply_commutative _ _).eqTrans
    (multiply_one_right _ (qnormSq_canonical _)))
  exact rationalLE_congr eq.eqSymm (.eqRefl _) h

theorem diagonalValue_le_of_entries (X h i A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      bounded (cell (Syn.shift X) (var 0) (Syn.shift i)) (Syn.shift A) (Syn.shift B))) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue unitWeight X h zero i)
      (multiply (squaredTolerance A B) (fraction h one)) := by
  have bound := sum_constant (Γ := Γ) h (squaredTolerance A B)
    (normalize_well_formed _ _ (positive_product _ _ hB hB))
  refine rationalLE_congr (.eqRefl _) bound
    (sum_monotone (normBody unitWeight) constantBody h (pairT X (pairT zero (pairT i i))) _ ?_)
  unfold termwiseLE
  ipra_enter [ht]
  rw [term_constant]
  exact normBody_term_le _ _ _ _ _ (rows.allOpen.wk.impE ht)

/-- Squared norm of column `i` in `polyStack left P d h k z` is bounded by `h * (A / B)^2`. -/
theorem polyStack_diagonalValue_le (left : Bool) (P d h k i z A B : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hB : Γ ⊢[PRAAx] le one B)
    (cells : Γ ⊢[PRAAx] polyEntries P d h i z A B) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue unitWeight (polyStack left P d h k z) (one * h) zero i)
      (multiply (squaredTolerance A B) (fraction h one)) := by
  let X := polyStack left P d h k z
  have eqH : Γ ⊢[PRAAx] diagonalValue unitWeight X (one * h) zero i ≐
      diagonalValue unitWeight X h zero i := by
    ipra_congr (diagonalValue unitWeight (var 0) (var 1) zero (var 2) : PTm 3)
      with [.eqRefl X, one_mul h, .eqRefl i] using [subst_diagonalValue]
  refine rationalLE_congr eqH.eqSymm (.eqRefl _) (diagonalValue_le_of_entries X h i A B hB ?_)
  unfold X
  ipra_enter [ht] with [hi, hB] using [CrossGramStackingAndSamples.subst_polyStack]
  ipra_scope t sh Δ shifting [P, d, h, k, z, i]
  have b := cells.allOpen.wk.impE ht
  refine bound_congr (at_stack left P' d' h' k' z' t i' ht hi).eqSymm (.eqRefl _) (.eqRefl _) ?_
  cases left
  · exact b
  · exact point_bound _ _ _ hB b

/-- Compare `h * (C / D)^2` with `gramRatio M_num M_den` via one cleared natural inequality. -/
theorem columnCap_le_gramRatio (h C D M_num M_den : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hM_den : Γ ⊢[PRAAx] le one M_den)
    (hc : Γ ⊢[PRAAx] le (h * (C * C) * M_den) (M_num * (D * D))) :
    Γ ⊢[PRAAx] rationalLE (multiply (squaredTolerance C D) (fraction h one))
      (gramRatio M_num M_den) := by
  have rep := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat (C * C)) (D * D) (sq_pos D hD))
    (fraction_represents h one (le_refl one))
  refine order_of_representations _ _ _ _ _ _ rep
    (normalize_preserves_value (ZT.ofNat M_num) M_den hM_den)
    (sq_mul_one_pos D hD) hM_den ?_
  ipra_zle sl (column_cap_cleared_le h C D M_num M_den hc)

/-- Compare `(h * (A / B)^2)^r` with `gramRatio S_num S_den` via one cleared natural inequality. -/
theorem hadamardCap_le_gramRatio (h A B r S_num S_den : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hS_den : Γ ⊢[PRAAx] le one S_den)
    (hc : Γ ⊢[PRAAx] le (pw (h * (A * A)) r * S_den) (S_num * pw (B * B) r)) :
    Γ ⊢[PRAAx] rationalLE (power (multiply (squaredTolerance A B) (fraction h one)) r)
      (gramRatio S_num S_den) := by
  have repProd := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat (A * A)) (B * B) (sq_pos B hB))
    (fraction_represents h one (le_refl one))
  have repNat : Γ ⊢[PRAAx] RationalArithmetic.represents
      (multiply (squaredTolerance A B) (fraction h one)) (ZT.ofNat (A * A * h)) (B * B * one) := by
    apply ZT.derive
    have h1 := ZT.toZ_eq repProd
    simpa only [ZT.toZ_mul, ZT.toZ_ofNat, IPRA.Q.mk_mul, map_mul, squaredTolerance] using h1
  have repPow := rational_power_representation _ _ _ r repNat
  refine order_of_representations _ _ _ _ _ _ repPow
    (normalize_preserves_value (ZT.ofNat S_num) S_den hS_den)
    (sq_pow_pos B r hB) hS_den ?_
  ipra_zle sl (hadamard_power_cleared_le h A B r S_num S_den hc)

/-- Derive a full `RowGramCompletion.side` bound on `polyStack` via uniform Hadamard on the
selected prefix and per-column caps on auxiliary columns. -/
theorem polyStack_side_of_columns (left : Bool) (P d h k r z A B C D S_num S_den M_num M_den : PTm n)
    (hr : Γ ⊢[PRAAx] le r k) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hS_den : Γ ⊢[PRAAx] le one S_den) (hM_den : Γ ⊢[PRAAx] le one M_den)
    (hS_price : Γ ⊢[PRAAx] le (pw (h * (A * A)) r * S_den) (S_num * pw (B * B) r))
    (hM_price : Γ ⊢[PRAAx] le (h * (C * C) * M_den) (M_num * (D * D)))
    (cols : Γ ⊢[PRAAx] polyColumns P d h k r z A B C D) :
    Γ ⊢[PRAAx] side unitWeight (polyStack left P d h k z) (one * h) k r zero
      (gramRatio S_num S_den) (gramRatio M_num M_den) := by
  refine .andI ?_ ?_
  · have hcols : Γ ⊢[PRAAx] columnCaps unitWeight (polyStack left P d h k z) (one * h) r zero
        (multiply (squaredTolerance A B) (fraction h one)) := by
      unfold columnCaps
      ipra_enter [hi] with [hr, hB, cols]
        using [CrossGramStackingAndSamples.subst_polyStack, subst_polyColumns]
      have hik := le_trans hi hr
      ipra_specialize cols at (var 0) as pair with [hik] using [polyColumns, subst_polyEntries]
      exact polyStack_diagonalValue_le left _ _ _ _ _ _ _ _ hik hB (pair.andE₁.impE hi)
    exact transitive
      (weighted_gram_hadamard unitWeight (polyStack left P d h k z) (one * h) r zero
        (multiply (squaredTolerance A B) (fraction h one)) hcols)
      (hadamardCap_le_gramRatio h A B r S_num S_den hB hS_den hS_price)
  · unfold auxiliaryColumns
    ipra_enter [hi, hri] with [hD, hM_den, hM_price, cols]
      using [CrossGramStackingAndSamples.subst_polyStack, subst_polyColumns,
        CrossGramStackingAndSamples.gramRatio, RationalIntegerNormalization.subst_normalize]
    ipra_specialize cols at (var 0) as pair with [hi] using [polyColumns, subst_polyEntries]
    exact transitive
      (polyStack_diagonalValue_le left _ _ _ _ _ _ _ _ hi hD (pair.andE₂.impE hri))
      (columnCap_le_gramRatio _ _ _ _ _ hD hM_den hM_price)

private theorem gridPair_of_read (T P Q d h k r z A B C D S_num S_den M_num M_den i : PTm n)
    (read : Γ ⊢[PRAAx] entry T i ≐ gridRow P Q d h k z)
    (hr : Γ ⊢[PRAAx] le r k) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hS_den : Γ ⊢[PRAAx] le one S_den) (hM_den : Γ ⊢[PRAAx] le one M_den)
    (hS_price : Γ ⊢[PRAAx] le (pw (h * (A * A)) r * S_den) (S_num * pw (B * B) r))
    (hM_price : Γ ⊢[PRAAx] le (h * (C * C) * M_den) (M_num * (D * D)))
    (colsL : Γ ⊢[PRAAx] polyColumns P d h k r z A B C D)
    (colsR : Γ ⊢[PRAAx] polyColumns Q d h k r z A B C D) :
    Γ ⊢[PRAAx] gramPair T h one one k r (gramRatio S_num S_den) (gramRatio M_num M_den) i := by
  unfold gridRow at read
  let u := entry T i
  have hL : Γ ⊢[PRAAx] stackedRows (fstT u) (fstT (sndT u)) h one one k ≐
      polyStack true P d h k z := by
    dsimp only [u, polyStack]
    ipra_congr (stackedRows (var 0) (var 1) (var 2) one one (var 3) : PTm 4)
      with [read.fstE, read.sndE.fstE, .eqRefl h, .eqRefl k] using [subst_stackedRows]
  have hR : Γ ⊢[PRAAx] stackedRows (fstT u) (sndT (sndT u)) h one one k ≐
      polyStack false Q d h k z := by
    dsimp only [u, polyStack]
    ipra_congr (stackedRows (var 0) (var 1) (var 2) one one (var 3) : PTm 4)
      with [read.fstE, read.sndE.sndE, .eqRefl h, .eqRefl k] using [subst_stackedRows]
  have sideL := polyStack_side_of_columns true P d h k r z A B C D S_num S_den M_num M_den
    hr hB hD hS_den hM_den hS_price hM_price colsL
  have sideR := polyStack_side_of_columns false Q d h k r z A B C D S_num S_den M_num M_den
    hr hB hD hS_den hM_den hS_price hM_price colsR
  unfold gramPair
  have castL : Γ ⊢[PRAAx] side unitWeight (stackedRows (fstT u) (fstT (sndT u)) h one one k)
      (one * h) k r zero (gramRatio S_num S_den) (gramRatio M_num M_den) := by
    ipra_rw [hL] using [LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion.subst_side]
    exact sideL
  have castR : Γ ⊢[PRAAx] side unitWeight (stackedRows (fstT u) (sndT (sndT u)) h one one k)
      (one * h) k r zero (gramRatio S_num S_den) (gramRatio M_num M_den) := by
    ipra_rw [hR] using [LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramCompletion.subst_side]
    exact sideR
  exact .andI castL castR

/-- Convert split polynomial entry bounds across all roots in `X` into `gramSideTests` on `gridTable`. -/
theorem gridTable_gramSideTests_of_samples (P Q d h k r X m A B C D S_num S_den M_num M_den : PTm n)
    (hr : Γ ⊢[PRAAx] le r k) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hS_den : Γ ⊢[PRAAx] le one S_den) (hM_den : Γ ⊢[PRAAx] le one M_den)
    (hS_price : Γ ⊢[PRAAx] le (pw (h * (A * A)) r * S_den) (S_num * pw (B * B) r))
    (hM_price : Γ ⊢[PRAAx] le (h * (C * C) * M_den) (M_num * (D * D)))
    (bounds : Γ ⊢[PRAAx] polySamples P Q d h k r X m A B C D) :
    Γ ⊢[PRAAx] gramSideTests (gridTable P Q d h k X m) h one one k m r
      (gramRatio S_num S_den) (gramRatio M_num M_den) := by
  unfold gramSideTests
  ipra_enter [hi] with [hr, hB, hD, hS_den, hM_den, hS_price, hM_price, bounds]
    using [CrossGramStackingAndSamples.subst_gridTable, subst_polySamples,
      CrossGramStackingAndSamples.gramRatio, RationalIntegerNormalization.subst_normalize]
  ipra_scope i sh Δ shifting [P, Q, d, h, k, r, X, m, A, B, C, D, S_num, S_den, M_num, M_den]
  have read := grid_read P' Q' d' h' k' X' m' i hi
  ipra_specialize bounds at i as pair with [hi] using [polySamples, subst_polyColumns]
  exact gridPair_of_read (gridTable P' Q' d' h' k' X' m') P' Q' d' h' k' r' (entry X' i)
    A' B' C' D' S_num' S_den' M_num' M_den' i read hr hB hD hS_den hM_den hS_price hM_price
    pair.andE₁ pair.andE₂

-- ============================================================================
-- Section 2: Root-independent polynomial coefficient tests
-- ============================================================================

def coeffSmall (P d R A B : PTm n) :=
  let G := coefficients P (succ d)
  le (size G R (length G) * B) (A * denominator G)

def coeffColumn (P d h i R A B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ coeffSmall (cell (Syn.shift P) (var 0) (Syn.shift i))
    (Syn.shift d) (Syn.shift R) (Syn.shift A) (Syn.shift B))

def coeffTable (P d h k r R A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶ coeffColumn (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift R) (Syn.shift A) (Syn.shift B)) ⋏
     (le (Syn.shift r) (var 0) ⟶ coeffColumn (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift R) (Syn.shift C) (Syn.shift D))))

ipra_subst coeffSmall [subst_size, subst_length, subst_coefficients, subst_denominator]
ipra_subst coeffColumn [subst_lt, subst_coeffSmall, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst coeffTable [subst_lt, subst_le, subst_coeffColumn, Syn.subst_shift, Syn.shift_subst]

theorem coeffSmall_bound (P d z R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z R one) (h : Γ ⊢[PRAAx] coeffSmall P d R A B) :
    Γ ⊢[PRAAx] bounded (value P d z) A B :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive (coefficients P (succ d))) hB h
    (size_prefix _ _ _ _ hz (le_refl _))

theorem coeffColumn_entries (P d h i z R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z R one) (s : Γ ⊢[PRAAx] coeffColumn P d h i R A B) :
    Γ ⊢[PRAAx] polyEntries P d h i z A B := by
  unfold polyEntries
  ipra_enter [ht] with [hB, hz] using [subst_bounded]
  exact coeffSmall_bound _ _ _ _ _ _ hB hz (s.allOpen.wk.impE ht)

theorem coeffTable_columns (P d h k r z R A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z R one) (s : Γ ⊢[PRAAx] coeffTable P d h k r R A B C D) :
    Γ ⊢[PRAAx] polyColumns P d h k r z A B C D := by
  unfold polyColumns
  ipra_enter [hi] with [hB, hD, hz] using [subst_bounded]
  have pair := s.allOpen.wk.impE hi
  exact .andI (.impI (coeffColumn_entries _ _ _ _ _ _ _ _ hB.wk hz.wk (pair.andE₁.wk.impE Prf.hyp0)))
    (.impI (coeffColumn_entries _ _ _ _ _ _ _ _ hD.wk hz.wk (pair.andE₂.wk.impE Prf.hyp0)))

theorem coeffTable_samples (P Q d h k r F X m R A B C D U V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (roots : Γ ⊢[PRAAx] rootRows F m X R U V)
    (s : Γ ⊢[PRAAx] coeffTable P d h k r R A B C D)
    (t : Γ ⊢[PRAAx] coeffTable Q d h k r R A B C D) :
    Γ ⊢[PRAAx] polySamples P Q d h k r X m A B C D := by
  unfold polySamples
  ipra_enter [hi] with [hB, hD, s, t] using [subst_coeffTable]
  have hz := (roots.allOpen.wk.impE hi).andE₁
  exact .andI (coeffTable_columns _ _ _ _ _ _ _ _ _ _ _ hB hD hz s)
    (coeffTable_columns _ _ _ _ _ _ _ _ _ _ _ hB hD hz t)

-- ============================================================================
-- Section 3: Modular power-remainder table tests & strict remainder pricing
-- ============================================================================

def reducedCellTest (C d F m R N L s r i A B C' D : PTm n) :=
  (lt i r ⟶ powerCellSmall C d (polynomial F m) m R N L A B s) ⋏
  (le r i ⟶ powerCellSmall C d (polynomial F m) m R N L C' D s)

def reducedLine (P d h F m R N L s r i A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ reducedCellTest (cell (Syn.shift P) (var 0) (Syn.shift i))
    (Syn.shift d) (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift N) (Syn.shift L)
    (Syn.shift s) (Syn.shift r) (Syn.shift i) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

def reducedTable (P d h F m R N L s k r A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ reducedLine (Syn.shift P) (Syn.shift d) (Syn.shift h)
    (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift N) (Syn.shift L) (Syn.shift s)
    (Syn.shift r) (var 0) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

ipra_subst reducedCellTest [subst_powerCellSmall, subst_polynomial]
ipra_subst reducedLine [subst_lt, subst_reducedCellTest, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst reducedTable [subst_lt, subst_reducedLine, Syn.subst_shift, Syn.shift_subst]

theorem reducedTable_columns (P d h F m R N L s k r A B C D z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one s)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (GaussianRationalHorner.evaluate (polynomial F m) z) N L)
    (t : Γ ⊢[PRAAx] reducedTable P d h F m R N L s k r A B C D) :
    Γ ⊢[PRAAx] polyColumns P d h k r z A B C D := by
  unfold polyColumns
  ipra_enter [hi] with [hm, hs, hB, hD, hL, hz, root]
    using [subst_bounded, GaussianRationalHorner.subst_evaluate, subst_polynomial]
  have row := t.allOpen.wk.impE hi
  ipra_split <;> unfold polyEntries
  · ipra_enter [hshort, ht] with [hm, hs, hB, hL, hz, root, row]
      using [subst_bounded, GaussianRationalHorner.subst_evaluate, subst_polynomial, subst_reducedLine]
    ipra_specialize row at (var 0) as both with [ht] using [reducedLine, subst_reducedCellTest, subst_cell]
    exact PowerRootReductionAndLowerFloors.powerCell_bound _ _ _ _ _ _ _ _ _ _ _ hm
      (GaussianPolynomialMonicCompanion.monic_length _ _ _)
      (GaussianPolynomialMonicCompanion.monic_head _ _ _)
      hs hB hL hz root (both.andE₁.impE hshort)
  · ipra_enter [haux, ht] with [hm, hs, hD, hL, hz, root, row]
      using [subst_bounded, GaussianRationalHorner.subst_evaluate, subst_polynomial, subst_reducedLine]
    ipra_specialize row at (var 0) as both with [ht] using [reducedLine, subst_reducedCellTest, subst_cell]
    exact PowerRootReductionAndLowerFloors.powerCell_bound _ _ _ _ _ _ _ _ _ _ _ hm
      (GaussianPolynomialMonicCompanion.monic_length _ _ _)
      (GaussianPolynomialMonicCompanion.monic_head _ _ _)
      hs hD hL hz root (both.andE₂.impE haux)

theorem reducedTable_samples (P Q d h F m R N L s k r A B C D X V : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one s)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le one L) (paid : Γ ⊢[PRAAx] le L V)
    (roots : Γ ⊢[PRAAx] rootRows F m X R N V)
    (left : Γ ⊢[PRAAx] reducedTable P d h F m R N L s k r A B C D)
    (right : Γ ⊢[PRAAx] reducedTable Q d h F m R N L s k r A B C D) :
    Γ ⊢[PRAAx] polySamples P Q d h k r X m A B C D := by
  unfold polySamples
  ipra_enter [hi] with [hm, hs, hB, hD, hL, paid, left, right] using [subst_reducedTable]
  have hz := roots.allOpen.wk.impE hi
  have root := GaussianCoefficientNameBounds.bounded_radius_mono_den hL paid hz.andE₂
  exact .andI
    (reducedTable_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hs hB hD hL hz.andE₁ root left)
    (reducedTable_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hs hB hD hL hz.andE₁ root right)

def strictCellTest (P d F m R s r i A B C D : PTm n) :=
  (lt i r ⟶ strictCell P d F m R A B s) ⋏ (le r i ⟶ strictCell P d F m R C D s)

def strictLine (P d h F m R s r i A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ strictCellTest (cell (Syn.shift P) (var 0) (Syn.shift i))
    (Syn.shift d) (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift s)
    (Syn.shift r) (Syn.shift i) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

def strictTable (P d h F m R s k r A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ strictLine (Syn.shift P) (Syn.shift d) (Syn.shift h)
    (Syn.shift F) (Syn.shift m) (Syn.shift R) (Syn.shift s) (Syn.shift r)
    (var 0) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D))

ipra_subst strictCellTest [subst_strictCell]
ipra_subst strictLine [subst_lt, subst_strictCellTest, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst strictTable [subst_lt, subst_strictLine, Syn.subst_shift, Syn.shift_subst]

theorem strictTable_to_reducedTable (P d h F m R N L s k r A B C D : PTm n)
    (room : Γ ⊢[PRAAx] le (strictAllowance P d h F m R N s k B D) L)
    (tests : Γ ⊢[PRAAx] strictTable P d h F m R s k r A B C D) :
    Γ ⊢[PRAAx] reducedTable P d h F m R N L s k r A B C D := by
  unfold reducedTable reducedLine
  ipra_enter [hi, ht] with [room, tests] using [subst_strictAllowance, subst_strictTable]
  ipra_scope [i, t] sh Δ shifting [P, d, h, F, m, R, N, L, s, k, B, D]
  ipra_specialize tests at i as row with [hi] using [strictTable, subst_strictLine]
  ipra_specialize row at t as both with [ht] using [strictLine, subst_cell, subst_strictCellTest]
  have paid := strictCost_budget P' d' h' F' m' R' N' L' s' k' i t B' D' hi ht room
  unfold reducedCellTest
  ipra_split
  · exact .impI (strict_affordable _ _ _ _ _ _ _ _ _ _ paid.andE₁.wk (both.andE₁.wk.impE Prf.hyp0))
  · exact .impI (strict_affordable _ _ _ _ _ _ _ _ _ _ paid.andE₂.wk (both.andE₂.wk.impE Prf.hyp0))

#print axioms normBody_term_le
#print axioms diagonalValue_le_of_entries
#print axioms polyStack_diagonalValue_le
#print axioms columnCap_le_gramRatio
#print axioms hadamardCap_le_gramRatio
#print axioms polyStack_side_of_columns
#print axioms gridTable_gramSideTests_of_samples
#print axioms coeffSmall_bound
#print axioms coeffColumn_entries
#print axioms coeffTable_columns
#print axioms coeffTable_samples
#print axioms reducedTable_columns
#print axioms reducedTable_samples
#print axioms strictTable_to_reducedTable

end LeanProofs.IPRA.Analysis.PolynomialTableHadamardBounds

-- ============================================================================
-- Section 4: Root-independent Hadamard tests on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation (sourceRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (GramRates toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.PolynomialTableHadamardBounds
  (coeffTable coeffTable_samples gridTable_gramSideTests_of_samples
   reducedTable_samples strictTable strictTable_to_reducedTable)
open _root_.LeanProofs.IPRA.Analysis.PowerRootReductionAndLowerFloors (strictAllowance)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (actual_root_rows polynomial residualNumerator stageDenominator stage_payments)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (shaped)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

def sourceRad : PTm n := sourceRadius (polynomial a.F a.degree)

/-- Cleared denominator positivity and natural Hadamard price checks for `(A/B, C/D)` vs `z`. -/
def ratePrices (r A B C D : PTm n) (z : GramRates n) : Fm PTm n :=
  le one B ⋏ le one D ⋏
  le (pw (a.rowCount * (A * A)) r * z.selectedDen) (z.selectedNum * pw (B * B) r) ⋏
  le (a.rowCount * (C * C) * z.shortDen) (z.shortNum * (D * D))

/-- Root-independent polynomial coefficient tests certifying `a.gramRateTests r W z`. -/
def coeffRateTests (r A B C D : PTm n) (z : GramRates n) : Fm PTm n :=
  a.ratePrices r A B C D z ⋏
  coeffTable a.left a.entryDegree a.rowCount a.columnCount r a.sourceRad A B C D ⋏
  coeffTable a.right a.entryDegree a.rowCount a.columnCount r a.sourceRad A B C D

/-- Root-independent strict modular power-remainder tests certifying `a.gramRateTests r W z`. -/
def strictRateTests (r A B C D s : PTm n) (z : GramRates n) : Fm PTm n :=
  le one s ⋏
  a.ratePrices r A B C D z ⋏
  strictTable a.left a.entryDegree a.rowCount a.F a.degree a.sourceRad s a.columnCount r A B C D ⋏
  strictTable a.right a.entryDegree a.rowCount a.F a.degree a.sourceRad s a.columnCount r A B C D

/-- Deduce `a.gramRateTests r W z` from root-independent `coeffRateTests`. -/
theorem gramRateTests_of_coeffRateTests (r W A B C D : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (pos : Γ ⊢[PRAAx] z.positive)
    (tests : Γ ⊢[PRAAx] a.coeffRateTests r A B C D z) :
    Γ ⊢[PRAAx] a.gramRateTests r W z := by
  let U := z.gramNum a.columnCount r
  let V := z.gramDen a.columnCount r
  let t := a.clock a.D U V a.gramCost
  let P := a.companion W
  let Q := appendZero (a.vector W)
  have p := stage_payments (Γ := Γ) a.F a.D P Q a.degree U V a.gramCost t
  have roots := actual_root_rows a.F a.degree _ hm p.andE₁
  unfold coeffRateTests ratePrices at tests
  ipra_rcases tests as ⟨⟨hB, hD, hSp, hMp⟩, hL, hR⟩
  have samp := coeffTable_samples a.left a.right a.entryDegree a.rowCount a.columnCount r a.F
    (a.gramRoots W U V) a.degree a.sourceRad A B C D (residualNumerator a.F a.degree) _
    hB hD roots hL hR
  exact gridTable_gramSideTests_of_samples a.left a.right a.entryDegree a.rowCount a.columnCount r
    (a.gramRoots W U V) a.degree A B C D z.selectedNum z.selectedDen z.shortNum z.shortDen
    hr hB hD pos.andE₁ pos.andE₂.andE₁ hSp hMp samp

/-- Deduce `a.gramNormBound r z` directly from root-independent `coeffRateTests`. -/
theorem gramNormBound_of_coeffTests (r W A B C D : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.coeffRateTests r A B C D z) :
    Γ ⊢[PRAAx] a.gramNormBound r z :=
  a.gramNormBound_of_tests r W z hm hh hr pos sep
    (a.gramRateTests_of_coeffRateTests r W A B C D z hm hr pos tests)

/-- Deduce `a.gramRateTests r W z` from root-independent `strictRateTests`. -/
theorem gramRateTests_of_strictRateTests (r W A B C D L s : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (pos : Γ ⊢[PRAAx] z.positive) (hL : Γ ⊢[PRAAx] le one L)
    (paid : Γ ⊢[PRAAx] le L
      (stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree
        (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost
        (a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost)))
    (roomL : Γ ⊢[PRAAx] le (strictAllowance a.left a.entryDegree a.rowCount a.F a.degree
      a.sourceRad (residualNumerator a.F a.degree) s a.columnCount B D) L)
    (roomR : Γ ⊢[PRAAx] le (strictAllowance a.right a.entryDegree a.rowCount a.F a.degree
      a.sourceRad (residualNumerator a.F a.degree) s a.columnCount B D) L)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A B C D s z) :
    Γ ⊢[PRAAx] a.gramRateTests r W z := by
  let U := z.gramNum a.columnCount r
  let V := z.gramDen a.columnCount r
  let D_st := stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree
    U V a.gramCost (a.clock a.D U V a.gramCost)
  have roots := actual_root_rows a.F a.degree D_st hm (le_trans hL paid)
  unfold strictRateTests ratePrices at tests
  ipra_rcases tests as ⟨hs, ⟨hB, hD, hSp, hMp⟩, hL_t, hR_t⟩
  have redL := strictTable_to_reducedTable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ roomL hL_t
  have redR := strictTable_to_reducedTable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ roomR hR_t
  have samp := reducedTable_samples a.left a.right a.entryDegree a.rowCount a.F a.degree a.sourceRad
    (residualNumerator a.F a.degree) L s a.columnCount r A B C D (a.gramRoots W U V) D_st
    hm hs hB hD hL paid roots redL redR
  exact gridTable_gramSideTests_of_samples a.left a.right a.entryDegree a.rowCount a.columnCount r
    (a.gramRoots W U V) a.degree A B C D z.selectedNum z.selectedDen z.shortNum z.shortDen
    hr hB hD pos.andE₁ pos.andE₂.andE₁ hSp hMp samp

/-- Deduce `a.gramNormBound r z` directly from root-independent `strictRateTests`. -/
theorem gramNormBound_of_strictTests (r W A B C D L s : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (hL : Γ ⊢[PRAAx] le one L) (sep : Γ ⊢[PRAAx] a.separable W)
    (paid : Γ ⊢[PRAAx] le L
      (stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree
        (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost
        (a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost)))
    (roomL : Γ ⊢[PRAAx] le (strictAllowance a.left a.entryDegree a.rowCount a.F a.degree
      a.sourceRad (residualNumerator a.F a.degree) s a.columnCount B D) L)
    (roomR : Γ ⊢[PRAAx] le (strictAllowance a.right a.entryDegree a.rowCount a.F a.degree
      a.sourceRad (residualNumerator a.F a.degree) s a.columnCount B D) L)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A B C D s z) :
    Γ ⊢[PRAAx] a.gramNormBound r z :=
  a.gramNormBound_of_tests r W z hm hh hr pos sep
    (a.gramRateTests_of_strictRateTests r W A B C D L s z hm hr pos hL paid roomL roomR tests)

/-- Deduce all three factor `norms` from root-independent `coeffRateTests` and gamma/volume samples. -/
theorem norms_of_coeffTests (r W A B C D K_G K_Z : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.coeffRateTests r A B C D z)
    (hG : Γ ⊢[PRAAx] a.samples a.G W z.gammaNum z.gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W z.volumeNum z.volumeDen K_Z) :
    Γ ⊢[PRAAx] a.norms r z :=
  a.norms_of_gram_samples r W K_G K_Z z hm hh hr pos sep
    (a.gramRateTests_of_coeffRateTests r W A B C D z hm hr pos tests) hG hZ

/-- Logarithmic bound on `a.q r` with ZERO `unitTest` witnesses and ZERO solver-root Gram evaluations. -/
theorem log_of_coeffTests_and_floors (r P D : PTm n) (b : HeightBudget n)
    (W A_col B_col C_col D_col K_G K_Z U_nz V_nz B_nz K_nz : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hV_nz : Γ ⊢[PRAAx] le one V_nz) (hB_nz : Γ ⊢[PRAAx] le one B_nz)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.coeffRateTests r A_col B_col C_col D_col (toGramRates b D (a.auxiliary r)))
    (hG : Γ ⊢[PRAAx] a.samples a.G W (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (hZ : Γ ⊢[PRAAx] a.samples a.Z W (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z)
    (caps_nz : Γ ⊢[PRAAx] a.floorCaps (a.H r) W U_nz V_nz B_nz K_nz)
    (low_nz : Γ ⊢[PRAAx] a.sampleFloors (a.H r) W U_nz V_nz B_nz K_nz) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.log_of_gram_samples_and_floors r P D b W K_G K_Z U_nz V_nz B_nz K_nz
    hm hh hr hD hV_nz hB_nz sep
    (a.gramRateTests_of_coeffRateTests r W A_col B_col C_col D_col
      (toGramRates b D (a.auxiliary r)) hm hr (toGramRates_positive b D (a.auxiliary r) hD) tests)
    hG hZ caps_nz low_nz

#print axioms gramRateTests_of_coeffRateTests
#print axioms gramNormBound_of_coeffTests
#print axioms gramRateTests_of_strictRateTests
#print axioms gramNormBound_of_strictTests
#print axioms norms_of_coeffTests
#print axioms log_of_coeffTests_and_floors

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
