import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.BalancedProfileAndSplitDiagonalCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicComputedArchimedeanBound
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIndexBound
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPairedIndex
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Foundations.ComputedRadiusAndBasisIndexBudgets

/-! # Computed-radius archimedean, power-basis, and two-sided index certificates

Zero-`GRH` module at arbitrary arity `n` extending
`BalancedProfileAndSplitDiagonalCertificates` with:
1. Unconditional computed-radius archimedean bounds for `norm F G m` via
   `RationalMonicComputedArchimedeanBound.budget` and
   `GaussianComputedCharacteristicRootBounds.cofinal_bound`, eliminating
   external `rootProductBounds` and `K_G`/`K_Z` witnesses.
2. Power-basis iteration certificates (`basisTestRow`, `basisTestChecks`) via
   `RationalMonicBasisTest.bound`.
3. Index-loss power-basis certificates (`indexBoundRow`, `indexBoundChecks`)
   via `RationalMonicIndexBound.bound` (no index theorem required).
4. Constant-change and two-sided paired index valuation bounds via
   `RationalMonicRepresentation.{index_value,paired_value}`.

Structured into two namespaces matching Waves 25–49:
1. `LeanProofs.IPRA.Analysis.ComputedRadiusAndBasisIndexCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ComputedRadiusAndBasisIndexCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianComputedCharacteristicRootBounds (cofinal_bound)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates
  (norm_bounded_of_rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cross_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (bounded_embed_iff embed)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest (bound test)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicComputedArchimedeanBound (budget)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicRepresentation
  (index index_value paired_value twoSided)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (embeddedMatrix norm subst_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero subst_nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows subst_rows)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.ComputedRadiusAndBasisIndexBudgets
  (mul_le_of_mul_one_le_and_mul_le zle_neg_mul_of_eq_add_mul_nat
   zle_neg_mul_of_eq_mul_nat zle_neg_mul_of_mul_le_and_le zle_neg_mul_zero_of_mul_le)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: power-basis and index-loss local certificate checks
-- ============================================================================

/-- Pointwise power-basis iteration test row for `norm (rows F m) G m`. -/
def basisTestRow (E_X : ZB) (e_bd : ZT 2) (p F G S_sc m N x : PTm n) : Fm PTm n :=
  test p F G m S_sc (e_bd.subst ![p, x]) ⋏
  (lt p N ⟶ zle (ZT.ofNat m * e_bd.subst ![p, x]) (E_X.val p x)) ⋏
  (le N p ⟶ zle (ZT.ofNat m * e_bd.subst ![p, x]) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm (rows F m) G m) S_sc N x`
via `RationalMonicBasisTest.test`. -/
def basisTestChecks (E_X : ZB) (e_bd : ZT 2) (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (rows (Syn.shift F) (Syn.shift m)) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    basisTestRow E_X e_bd (var 0) (Syn.shift F) (Syn.shift G)
      (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x))

/-- Pointwise index-loss power-basis test row for `norm (rows F m) G m`. -/
def indexBoundRow (E_X : ZB) (e_bd : ZT 2) (p F G S_sc v_loss m N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.test p F G m S_sc v_loss (e_bd.subst ![p, x]) ⋏
  (lt p N ⟶ zle (ZT.ofNat m * e_bd.subst ![p, x]) (E_X.val p x)) ⋏
  (le N p ⟶ zle (ZT.ofNat m * e_bd.subst ![p, x]) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (norm (rows F m) G m) S_sc N x`
via `RationalMonicIndexBound.test` with digit-loss schedule `v_f`. -/
def indexBoundChecks (E_X : ZB) (e_bd : ZT 2) (v_f : PTm 2) (F G S_sc m N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (norm (rows (Syn.shift F) (Syn.shift m)) (Syn.shift G) (Syn.shift m)))) ⟶
    prime (var 0) ⟶
    indexBoundRow E_X e_bd (var 0) (Syn.shift F) (Syn.shift G)
      (Syn.shift S_sc) (inst2 v_f (var 0) (Syn.shift x))
      (Syn.shift m) (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Unconditional archimedean bound on `norm F G m` at the computed radius `budget F G m / 1`. -/
theorem norm_bounded_computed_one (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) (budget F G m) one :=
  norm_bounded_of_rootProductBounds F G m (budget F G m) one zero
    hm (le_refl one) (cofinal_bound (embeddedMatrix F G m) m hm)

/-- 2. Lift the computed-radius bound to any rational cap `U / V` with `budget F G m * V ≤ U`. -/
theorem norm_bounded_of_computed_budget (F G m U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hv : Γ ⊢[PRAAx] le one V)
    (hbud : Γ ⊢[PRAAx] le (budget F G m * V) U) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) U V := by
  have h1 := (bounded_embed_iff (norm F G m) (budget F G m) (le_refl one)).iffMp
    (norm_bounded_computed_one F G m hm)
  exact (bounded_embed_iff (norm F G m) U hv).iffMpr
    (mul_le_of_mul_one_le_and_mul_le (zabs (numeratorOf (norm F G m)))
      (budget F G m) U V (denominatorOf (norm F G m)) h1 hbud)

/-- 3. Cleared cross-multiplication test for `norm F G m` against the computed radius. -/
theorem norm_cross_bound_of_computed_budget (F G m bot top : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hcross : Γ ⊢[PRAAx] le (budget F G m * bot) top) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf (norm F G m)) * bot) (top * denominatorOf (norm F G m)) :=
  cross_bound (norm F G m) (budget F G m) one bot top (le_refl one)
    (norm_bounded_computed_one F G m hm)
    (le_congr (.eqRefl _) (by ipra_ring) hcross)

/-- 4. Derive a scaled valuation upper bound on `norm (rows F m) G m` from `RationalMonicBasisTest.test`. -/
theorem basisTest_to_bound (p F G m S_sc : PTm n) (e bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) G m))
    (ht : Γ ⊢[PRAAx] test p F G m S_sc e)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm (rows F m) G m))) bound :=
  zle_neg_mul_of_mul_le_and_le S_sc m _ e bound
    (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound p F G m S_sc e hp hm hG hn ht) hB

/-- 5. Convert `basisTestRow` into `scalarValRow E_X p (norm (rows F m) G m) S_sc N x`. -/
theorem basisTestRow_to_scalarValRow (E_X : ZB) (e_bd : ZT 2)
    (p F G S_sc m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) G m))
    (row : Γ ⊢[PRAAx] basisTestRow E_X e_bd p F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm (rows F m) G m) S_sc N x := by
  have ht := row.andE₁
  have hlt := row.andE₂.andE₁
  have hge := row.andE₂.andE₂
  exact .andI
    (.impI (basisTest_to_bound p F G m S_sc (e_bd.subst ![p, x]) (E_X.val p x)
      hp.wk hm.wk hG.wk hn.wk ht.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (zle_neg_mul_zero_of_mul_le S_sc m _ (e_bd.subst ![p, x])
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicBasisTest.bound p F G m S_sc (e_bd.subst ![p, x]) hp.wk hm.wk hG.wk hn.wk ht.wk)
      (hge.wk.impE Prf.hyp0)))

/-- 6. Convert `basisTestChecks` into `scalarValChecks E_X (norm (rows F m) G m) S_sc N x`. -/
theorem basisTestChecks_to_scalarValChecks (E_X : ZB) (e_bd : ZT 2)
    (F G S_sc m N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) G m))
    (src : Γ ⊢[PRAAx] basisTestChecks E_X e_bd F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm (rows F m) G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm (rows F m) G m) =
      norm (rows (Syn.shift F) (Syn.shift m)) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm, subst_rows]]
  ipra_enter [hlt, hp] with [hm, hG, hn] using
    [subst_rowShape, subst_nonzero, subst_norm, subst_rows]
  exact basisTestRow_to_scalarValRow E_X e_bd (var 0)
    (Syn.shift F) (Syn.shift G) (Syn.shift S_sc) (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp hm hG hn ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 7. Derive a scaled valuation upper bound on `norm (rows F m) G m` from `RationalMonicIndexBound.test`. -/
theorem indexBound_to_bound (p F G m S_sc v_loss : PTm n) (e bound : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) G m))
    (ht : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.test p F G m S_sc v_loss e)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) bound) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm (rows F m) G m))) bound :=
  zle_neg_mul_of_mul_le_and_le S_sc m _ e bound
    (_root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.bound p F G m S_sc v_loss e hp hm hG hn ht) hB

/-- 8. Convert `indexBoundRow` into `scalarValRow E_X p (norm (rows F m) G m) S_sc N x`. -/
theorem indexBoundRow_to_scalarValRow (E_X : ZB) (e_bd : ZT 2)
    (p F G S_sc v_loss m N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) G m))
    (row : Γ ⊢[PRAAx] indexBoundRow E_X e_bd p F G S_sc v_loss m N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (norm (rows F m) G m) S_sc N x := by
  have ht := row.andE₁
  have hlt := row.andE₂.andE₁
  have hge := row.andE₂.andE₂
  exact .andI
    (.impI (indexBound_to_bound p F G m S_sc v_loss (e_bd.subst ![p, x]) (E_X.val p x)
      hp.wk hm.wk hG.wk hn.wk ht.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (zle_neg_mul_zero_of_mul_le S_sc m _ (e_bd.subst ![p, x])
      (_root_.LeanProofs.IPRA.Analysis.RationalMonicIndexBound.bound p F G m S_sc v_loss
        (e_bd.subst ![p, x]) hp.wk hm.wk hG.wk hn.wk ht.wk)
      (hge.wk.impE Prf.hyp0)))

/-- 9. Convert `indexBoundChecks` into `scalarValChecks E_X (norm (rows F m) G m) S_sc N x`. -/
theorem indexBoundChecks_to_scalarValChecks (E_X : ZB) (e_bd : ZT 2) (v_f : PTm 2)
    (F G S_sc m N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) G m))
    (src : Γ ⊢[PRAAx] indexBoundChecks E_X e_bd v_f F G S_sc m N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (norm (rows F m) G m) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (norm (rows F m) G m) =
      norm (rows (Syn.shift F) (Syn.shift m)) (Syn.shift G) (Syn.shift m) by
    simp only [Syn.shift, subst_norm, subst_rows]]
  ipra_enter [hlt, hp] with [hm, hG, hn] using
    [subst_rowShape, subst_nonzero, subst_norm, subst_rows]
  exact indexBoundRow_to_scalarValRow E_X e_bd (var 0)
    (Syn.shift F) (Syn.shift G) (Syn.shift S_sc)
    (inst2 v_f (var 0) (Syn.shift x))
    (Syn.shift m) (Syn.shift N) (Syn.shift x)
    hp hm hG hn ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 10. Nonvanishing and scaled valuation upper bound for a constant-matrix coordinate change norm. -/
theorem scalar_index_norm_bound (p F m A k d S_sc : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A k))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * value p (determinant A k))) B) :
    Γ ⊢[PRAAx] nonzero (index F m A k d) ⋏
      zle (-(ZT.ofNat S_sc * value p (index F m A k d))) B := by
  have iv := index_value p F m A k d hp hm hn
  exact .andI iv.andE₁
    (zle_neg_mul_of_eq_mul_nat S_sc m _ (value p (determinant A k)) B iv.andE₂ hB)

/-- 11. Nonvanishing and scaled valuation upper bound for a two-sided paired index change. -/
theorem paired_twoSided_norm_bound (p F m A k d X Y S_sc : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k))
    (e : Γ ⊢[PRAAx] twoSided F m A k d X Y)
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm (rows F m) X m)) -
        ZT.ofNat (S_sc * (two * m)) * value p (determinant A k)) B) :
    Γ ⊢[PRAAx] nonzero (norm (rows F m) Y m) ⋏
      zle (-(ZT.ofNat S_sc * value p (norm (rows F m) Y m))) B := by
  have pv := paired_value p F m A k d X Y hp hm hx hy hn ha e
  exact .andI pv.andE₁
    (zle_neg_mul_of_eq_add_mul_nat S_sc m _ (value p (norm (rows F m) X m))
      (value p (determinant A k)) B pv.andE₂ hB)

#print axioms norm_bounded_computed_one
#print axioms norm_bounded_of_computed_budget
#print axioms norm_cross_bound_of_computed_budget
#print axioms basisTest_to_bound
#print axioms basisTestRow_to_scalarValRow
#print axioms basisTestChecks_to_scalarValChecks
#print axioms indexBound_to_bound
#print axioms indexBoundRow_to_scalarValRow
#print axioms indexBoundChecks_to_scalarValChecks
#print axioms scalar_index_norm_bound
#print axioms paired_twoSided_norm_bound

end LeanProofs.IPRA.Analysis.ComputedRadiusAndBasisIndexCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.ComputedRadiusAndBasisIndexCertificates
  (basisTestChecks basisTestChecks_to_scalarValChecks
   indexBoundChecks indexBoundChecks_to_scalarValChecks
   norm_bounded_of_computed_budget)
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicComputedArchimedeanBound (budget)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows)
open _root_.LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates
  (shortLongGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withMonicNormScalars` from computed-radius budgets
(eliminates `rootProductBounds`, `K_G`, and `K_Z`). -/
theorem direct_monicNorm_norms_of_computedBudget (a : CorrectedGramData n)
    (r D F_G G_G d_G_n F_Z G_Z d_Z_n : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (haG : Γ ⊢[PRAAx] le (budget F_G G_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      (toGramRates b D (a.auxiliary r)).gammaNum)
    (haZ : Γ ⊢[PRAAx] le (budget F_Z G_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      (toGramRates b D (a.auxiliary r)).volumeNum) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_bounded_of_computed_budget F_G G_G d_G_n _ _ hdG hVG haG)
    (norm_bounded_of_computed_budget F_Z G_Z d_Z_n _ _ hdZ hVZ haZ)

/-- 13. Direct logarithmic bound on `a.withMonicNormScalars` from computed-radius budgets
(eliminates `rootProductBounds`, `K_G`, and `K_Z`). -/
theorem direct_monicNorm_log_of_computedBudget (a : CorrectedGramData n)
    (r P D F_G G_G d_G_n F_Z G_Z d_Z_n : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Γ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Γ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (haG : Γ ⊢[PRAAx] le (budget F_G G_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      (toGramRates b D (a.auxiliary r)).gammaNum)
    (haZ : Γ ⊢[PRAAx] le (budget F_Z G_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      (toGramRates b D (a.auxiliary r)).volumeNum) :
    Γ ⊢[PRAAx] logBound ((a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hqG_nz hqZ_nz hD_rk
    (norm_bounded_of_computed_budget F_G G_G d_G_n _ _ hdG hVG haG)
    (norm_bounded_of_computed_budget F_Z G_Z d_Z_n _ _ hdZ hVZ haZ)

/-- 14. Joint `nonzero` and `signedBounds` using `shortLongGramChecks` and `basisTestChecks`. -/
theorem shortLong_and_basisTest_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (e_G_bd e_Z_bd : ZT 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G_n) (hdZ : Δ ⊢[PRAAx] le one d_Z_n)
    (hGG : Δ ⊢[PRAAx] rowShape G_G d_G_n zero) (hGZ : Δ ⊢[PRAAx] rowShape G_Z d_Z_n zero)
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm (rows F_G d_G_n) G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm (rows F_Z d_Z_n) G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] basisTestChecks (fees G_zb one a.degree) e_G_bd F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] basisTestChecks (fees Z_zb one a.degree) e_Z_bd F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars (rows F_G d_G_n) G_G d_G_n (rows F_Z d_Z_n) G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm (rows F_G d_G_n) G_G d_G_n) (norm (rows F_Z d_Z_n) G_Z d_Z_n)
    r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (basisTestChecks_to_scalarValChecks (fees G_zb one a.degree) e_G_bd F_G G_G S_sc d_G_n N (var 0)
      hdG hGG hqG_nz hG_chk)
    (basisTestChecks_to_scalarValChecks (fees Z_zb one a.degree) e_Z_bd F_Z G_Z S_sc d_Z_n N (var 0)
      hdZ hGZ hqZ_nz hZ_chk)

/-- 15. Joint `nonzero` and `signedBounds` using `shortLongGramChecks` and `indexBoundChecks`. -/
theorem shortLong_and_indexBound_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (e_G_bd e_Z_bd : ZT 2) (v_G_f v_Z_f : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hdG : Δ ⊢[PRAAx] le one d_G_n) (hdZ : Δ ⊢[PRAAx] le one d_Z_n)
    (hGG : Δ ⊢[PRAAx] rowShape G_G d_G_n zero) (hGZ : Δ ⊢[PRAAx] rowShape G_Z d_Z_n zero)
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm (rows F_G d_G_n) G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm (rows F_Z d_Z_n) G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] indexBoundChecks (fees G_zb one a.degree) e_G_bd v_G_f F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] indexBoundChecks (fees Z_zb one a.degree) e_Z_bd v_Z_f F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars (rows F_G d_G_n) G_G d_G_n (rows F_Z d_Z_n) G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm (rows F_G d_G_n) G_G d_G_n) (norm (rows F_Z d_Z_n) G_Z d_Z_n)
    r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (indexBoundChecks_to_scalarValChecks (fees G_zb one a.degree) e_G_bd v_G_f F_G G_G S_sc d_G_n N (var 0)
      hdG hGG hqG_nz hG_chk)
    (indexBoundChecks_to_scalarValChecks (fees Z_zb one a.degree) e_Z_bd v_Z_f F_Z G_Z S_sc d_Z_n N (var 0)
      hdZ hGZ hqZ_nz hZ_chk)

/-- 16. All three factor `norms` for scaled split-buffer tables with monic-norm scalars
from computed-radius budgets. -/
theorem monicNormScaledSplit_norms_of_computedBudget (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (haG : Γ ⊢[PRAAx] le (budget F_G G_G d_G_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum)
    (haZ : Γ ⊢[PRAAx] le (budget F_Z G_Z d_Z_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).direct_monicNorm_norms_of_computedBudget
    r D F_G G_G d_G_n F_Z G_Z d_Z_n b W A_col B_col C_col D_col s_rem
    hm hh hr hD hdG hdZ sep tests haG haZ

/-- 17. All three factor `norms` for binary-addressed tables with monic-norm scalars
from computed-radius budgets. -/
theorem monicNormBinaryAddressed_norms_of_computedBudget (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (haG : Γ ⊢[PRAAx] le (budget F_G G_G d_G_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum)
    (haZ : Γ ⊢[PRAAx] le (budget F_Z G_Z d_Z_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicNormScaledSplit_norms_of_computedBudget B_P B_Q G_aux m_G f_aux x N r d_out D
    F_G G_G d_G_n F_Z G_Z d_Z_n b W A_col B_col C_col D_col s_rem
    hm hh hr hD hdG hdZ sep tests haG haZ

#print axioms direct_monicNorm_norms_of_computedBudget
#print axioms direct_monicNorm_log_of_computedBudget
#print axioms shortLong_and_basisTest_settled_at
#print axioms shortLong_and_indexBound_settled_at
#print axioms monicNormScaledSplit_norms_of_computedBudget
#print axioms monicNormBinaryAddressed_norms_of_computedBudget

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
