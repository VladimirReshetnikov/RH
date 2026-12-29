import IPRADerivations.Foundations.CompressedDegreeBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.MixedTableColumnCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedCompression
import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedWeights

/-! # Degree-compressed mixed and short-column polynomial table certificates

Zero-`GRH` module at arbitrary arity `n` extending
`MixedTableColumnCertificates` with entrywise Horner degree compression
(`RationalScalarRows.compressedTable F m A h k e d_out`):
1. Lifts `fits`, `fitsTail`, `shortFitsTable`, `RationalWeightedGram.columns`,
   and `RationalWeightedGramPrice.test` through Horner compression at any
   target degree `d_out`, preventing degree doubling (`d → d + d`) in
   `strictRateTests` while keeping finite-place checks strictly on the raw
   input tables.
2. Packages `compressedShortGramChecks`, `compressedMixedGramChecks`, and
   `compressedGraphGramChecks` (fixing `B_P = S W_P L_P r`,
   `B_Q = S W_Q L_Q r` with automatic `integralRect` discharge).
3. Bridges directly into `CorrectedGramData.withCompressedTables`,
   `withCompressedMixedTables`, `withCompressedGraphTables`, prescribed
   scalars, and exact-fee `S = one` cancellation.

Structured into two namespaces matching Waves 25–38:
1. `LeanProofs.IPRA.Analysis.CompressedTableCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.CompressedTableCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms
  (cell subst_cell)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTailRow mixedFitsTest mixedFitsTest_to_weightedGramPrice
   mixedGraphTest subst_fitsTail subst_fitsTailRow)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns (S spec subst_S)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integral_of_integer)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns (mixed subst_mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (ratio value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (subst_power)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (compress compressedTable compressed_at subst_compressedTable weighted_compress)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (column columnRow columns subst_columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits subst_fits)
open _root_.LeanProofs.IPRA.Analysis.ShortColumnScanAndUnitScalarCertificates
  (shortFitsCell shortFitsRow shortFitsTable shortFitsTest
   shortFitsTest_to_weightedGramPrice subst_shortFitsCell subst_shortFitsRow
   subst_shortFitsTable)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (subst_flag)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem inst_shift_zt {k : ℕ} (t : PTm k) (u : ZT k) :
    (u.subst (fun j => var j.succ)).subst (Syn.inst t) = u := by
  cases u with
  | mk p q =>
    simp only [ZT.subst, ZT.mk.injEq]
    constructor <;> (change Syn.subst (Syn.inst t) (Syn.shift _) = _; simp [Syn.subst_shift, Syn.inst])

-- ============================================================================
-- Definitions: degree-compressed short, mixed, and graph Gram checks
-- ============================================================================

def compressedShortProbe (p r F m P Q h k d d_out S_sc : PTm n) (u e : ZT n) : Fm PTm n :=
  gramException p F m (compressedTable F m P h k d d_out) (compressedTable F m Q h k d d_out)
    h k d_out e ⟶ shortFitsTest p r F m P Q h k d S_sc u e

def compressedShortNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q h k d d_out S_sc N x : PTm n) (u : ZT n) : Fm PTm n :=
  (lt p N ⟶ compressedShortProbe p r F m P Q h k d d_out S_sc u (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ compressedShortProbe p r F m P Q h k d d_out S_sc u (ZT.ofNat zero))

/-- Compressed short-column Gram finite-place certificate at target degree `d_out`. -/
def compressedShortGramChecks (a E_I : ZB) (c : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (compressedTable (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out))
      (compressedTable (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    compressedShortNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x) (u_D.subst ![var 0, Syn.shift x]))

def compressedMixedProbe (p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc : PTm n)
    (u w_P w_Q e : ZT n) : Fm PTm n :=
  gramException p F m
    (compressedTable F m (mixed P B_P X_P h r k d) h k (d + d) d_out)
    (compressedTable F m (mixed Q B_Q X_Q h r k d) h k (d + d) d_out)
    h k d_out e ⟶ mixedFitsTest p r F m P Q B_P B_Q X_P X_Q h k d S_sc u w_P w_Q e

def compressedMixedNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc N x : PTm n) (u w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ compressedMixedProbe p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc u w_P w_Q
    (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ compressedMixedProbe p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc u w_P w_Q
    (ZT.ofNat zero))

/-- Compressed mixed right-changed and auxiliary-cleared Gram certificate at target degree `d_out`. -/
def compressedMixedGramChecks (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (compressedTable (Syn.shift F) (Syn.shift m)
        (mixed (Syn.shift P) (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
        (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d) (Syn.shift d_out))
      (compressedTable (Syn.shift F) (Syn.shift m)
        (mixed (Syn.shift Q) (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
        (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    compressedMixedNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift B_P) (Syn.shift B_Q)
      (Syn.shift X_P) (Syn.shift X_Q) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

def compressedGraphProbe (p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc : PTm n)
    (u w_P w_Q e : ZT n) : Fm PTm n :=
  gramException p F m
    (compressedTable F m (mixed P (S W_P L_P r) X_P h r k d) h k (d + d) d_out)
    (compressedTable F m (mixed Q (S W_Q L_Q r) X_Q h r k d) h k (d + d) d_out)
    h k d_out e ⟶ mixedGraphTest p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d S_sc u w_P w_Q e

def compressedGraphNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc N x : PTm n) (u w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ compressedGraphProbe p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc u w_P w_Q
    (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ compressedGraphProbe p r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc u w_P w_Q
    (ZT.ofNat zero))

/-- Graph-basis compressed mixed Gram certificate (no `integralRect` hypotheses). -/
def compressedGraphGramChecks (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (compressedTable (Syn.shift F) (Syn.shift m)
        (mixed (Syn.shift P) (S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r)) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
        (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d) (Syn.shift d_out))
      (compressedTable (Syn.shift F) (Syn.shift m)
        (mixed (Syn.shift Q) (S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r)) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
        (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    compressedGraphNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift W_P) (Syn.shift L_P) (Syn.shift W_Q) (Syn.shift L_Q)
      (Syn.shift X_P) (Syn.shift X_Q) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Horner degree compression preserves `RationalWeightedLocal.fits`. -/
theorem fits_compressed (p F m C e d_out : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (h : Γ ⊢[PRAAx] fits p C (succ e) u) :
    Γ ⊢[PRAAx] fits p (compress F m C e d_out) (succ d_out) u := by
  have vr := value_ratio p u.pos u.neg hp
  exact (coefficients_iff_exponent _ _ hp vr).iffMp
    (weighted_compress d_out hp hm hf ((coefficients_iff_exponent _ _ hp vr).iffMpr h))

/-- 2. Horner degree compression preserves `fitsTail`. -/
theorem fitsTail_compressed (p F m A h k l e d_out : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (src : Γ ⊢[PRAAx] fitsTail p A h k l e u) :
    Γ ⊢[PRAAx] fitsTail p (compressedTable F m A h l e d_out) h k l d_out u := by
  unfold fitsTail fitsTailRow
  ipra_enter [ht, hi, hj] with [hp, hm, hf, src]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_coefficients,
      subst_fitsTail, subst_fitsTailRow, subst_compressedTable, subst_fits, subst_cell]
  ipra_scope [t, i] sh Δ
  ipra_specialize src at t as row with [ht] using [fitsTail, subst_fitsTailRow, inst_shift_zt]
  ipra_specialize row at i as cel with [hi, hj] using [fitsTailRow, subst_fits, subst_cell, inst_shift_zt]
  ipra_rw [compressed_at _ _ _ _ _ _ _ _ _ ht hi] using [subst_fits]
  exact fits_compressed _ _ _ _ _ _ _ hp hm hf cel

/-- 3. Horner degree compression preserves `shortFitsTable`. -/
theorem shortFitsTable_compressed (p r F m A h k e d_out : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (src : Γ ⊢[PRAAx] shortFitsTable p r A h k e u) :
    Γ ⊢[PRAAx] shortFitsTable p r (compressedTable F m A h k e d_out) h k d_out u := by
  unfold shortFitsTable shortFitsRow shortFitsCell
  ipra_enter [ht, hi] with [hp, hm, hf, src]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_coefficients,
      subst_shortFitsTable, subst_shortFitsRow, subst_shortFitsCell,
      subst_compressedTable, subst_fits, subst_cell, ZT.subst_ofNat]
  ipra_scope [t, i] sh Δ
  ipra_specialize src at t as row with [ht] using [shortFitsTable, subst_shortFitsRow, inst_shift_zt]
  ipra_specialize row at i as cel with [hi] using [shortFitsRow, subst_shortFitsCell, subst_cell, inst_shift_zt]
  ipra_rw [compressed_at _ _ _ _ _ _ _ _ _ ht hi] using [subst_fits]
  refine .andI (.impI ?_) (.impI ?_)
  · exact fits_compressed _ _ _ _ _ _ _ hp.wk hm.wk hf.wk (cel.andE₁.wk.impE Prf.hyp0)
  · exact fits_compressed _ _ _ _ _ _ _ hp.wk hm.wk hf.wk (cel.andE₂.wk.impE Prf.hyp0)

/-- 4. Horner degree compression preserves `RationalWeightedGram.columns`. -/
theorem columns_compressed (p q r F m A h k e d_out : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (ha : Γ ⊢[PRAAx] columns p q r A h k e) :
    Γ ⊢[PRAAx] columns p q r (compressedTable F m A h k e d_out) h k d_out := by
  unfold columns columnRow
  ipra_enter [ht, hi] with [hp, hm, hf, ha]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_coefficients, subst_columns, subst_compressedTable, subst_power, subst_flag,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients, subst_cell]
  ipra_rw [compressed_at _ _ _ _ _ _ _ _ _ ht hi]
    using [_root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients]
  exact weighted_compress _ hp hm hf (column _ _ _ _ _ _ _ _ _ ha ht hi)

/-- 5. Horner degree compression lifts `RationalWeightedGramPrice.test` from `e` to `d_out`. -/
theorem weightedGramPrice_compressed (p r F m P Q h k e d_out S_sc : PTm n) (u g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] test p r F m P Q h k e S_sc u g) :
    Γ ⊢[PRAAx] test p r F m (compressedTable F m P h k e d_out)
      (compressedTable F m Q h k e d_out) h k d_out S_sc u g :=
  .andI (.andI src.andE₁.andE₁
    (.andI (columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm src.andE₁.andE₁ src.andE₁.andE₂.andE₁)
      (columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm src.andE₁.andE₁ src.andE₁.andE₂.andE₂)))
    src.andE₂

/-- 6. Convert `compressedShortProbe` into `columnShiftProbe` on the compressed tables. -/
theorem compressedShortProbe_to_columnShift (p r F m P Q h k d d_out S_sc : PTm n) (u e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] compressedShortProbe p r F m P Q h k d d_out S_sc u e) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (compressedTable F m P h k d d_out) (compressedTable F m Q h k d d_out) h k d_out S_sc u e :=
  .impI (weightedGramPrice_compressed p r F m P Q h k d d_out S_sc u e hp.wk hm.wk
    (shortFitsTest_to_weightedGramPrice p r F m P Q h k d S_sc u e hp.wk (src.wk.impE Prf.hyp0)))

/-- 7. Convert `compressedShortGramChecks` into `columnShiftGramChecks` on the compressed tables. -/
theorem compressedShortGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] compressedShortGramChecks a E_I c u_D r F m P Q h k d d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m
      (compressedTable F m P h k d d_out) (compressedTable F m Q h k d d_out) h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  have eP := subst_compressedTable (fun i => var i.succ) F m P h k d d_out
  have eQ := subst_compressedTable (fun i => var i.succ) F m Q h k d d_out
  rw [show Syn.shift (compressedTable F m P h k d d_out) =
      compressedTable (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out) from eP,
    show Syn.shift (compressedTable F m Q h k d d_out) =
      compressedTable (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift d_out) from eQ]
  ipra_enter [hlt, hp] with [hm]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (compressedShortProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (compressedShortProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk (row.andE₂.wk.impE Prf.hyp0)))

/-- 8. Convert `mixedFitsTest` into compressed `RationalWeightedGramPrice.test` at degree `d_out`. -/
theorem compressedMixedTest_to_weightedGramPrice
    (p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc : PTm n) (u w_P w_Q e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] mixedFitsTest p r F m P Q B_P B_Q X_P X_Q h k d S_sc u w_P w_Q e) :
    Γ ⊢[PRAAx] test p r F m
      (compressedTable F m (mixed P B_P X_P h r k d) h k (d + d) d_out)
      (compressedTable F m (mixed Q B_Q X_Q h r k d) h k (d + d) d_out)
      h k d_out S_sc u e :=
  weightedGramPrice_compressed p r F m
    (mixed P B_P X_P h r k d) (mixed Q B_Q X_Q h r k d) h k (d + d) d_out S_sc u e hp hm
    (mixedFitsTest_to_weightedGramPrice p r F m P Q B_P B_Q X_P X_Q h k d S_sc u w_P w_Q e hp hrk src)

/-- 9. Convert `compressedMixedProbe` into `columnShiftProbe` on the compressed mixed tables. -/
theorem compressedMixedProbe_to_columnShift
    (p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc : PTm n) (u w_P w_Q e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] compressedMixedProbe p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc u w_P w_Q e) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (compressedTable F m (mixed P B_P X_P h r k d) h k (d + d) d_out)
      (compressedTable F m (mixed Q B_Q X_Q h r k d) h k (d + d) d_out)
      h k d_out S_sc u e :=
  .impI (compressedMixedTest_to_weightedGramPrice p r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc
    u w_P w_Q e hp.wk hm.wk hrk.wk (src.wk.impE Prf.hyp0))

/-- 10. Convert `compressedMixedGramChecks` into `columnShiftGramChecks` on the compressed mixed tables. -/
theorem compressedMixedGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] compressedMixedGramChecks a E_I c u_D w_P w_Q r F m P Q B_P B_Q X_P X_Q h k d d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m
      (compressedTable F m (mixed P B_P X_P h r k d) h k (d + d) d_out)
      (compressedTable F m (mixed Q B_Q X_Q h r k d) h k (d + d) d_out)
      h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  have eP : Syn.shift (compressedTable F m (mixed P B_P X_P h r k d) h k (d + d) d_out) =
      compressedTable (Syn.shift F) (Syn.shift m)
        (mixed (Syn.shift P) (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
        (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d) (Syn.shift d_out) := by
    rw [show Syn.shift (compressedTable F m (mixed P B_P X_P h r k d) h k (d + d) d_out) =
        compressedTable (Syn.shift F) (Syn.shift m) (Syn.shift (mixed P B_P X_P h r k d))
          (Syn.shift h) (Syn.shift k) (Syn.shift (d + d)) (Syn.shift d_out) from
        subst_compressedTable (fun i => var i.succ) _ _ _ _ _ _ _,
      show Syn.shift (mixed P B_P X_P h r k d) =
        mixed (Syn.shift P) (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d) from
        subst_mixed (fun i => var i.succ) _ _ _ _ _ _ _,
      show Syn.shift (d + d) = Syn.shift d + Syn.shift d from
        PTm.subst_add (fun i => var i.succ) d d]
  have eQ : Syn.shift (compressedTable F m (mixed Q B_Q X_Q h r k d) h k (d + d) d_out) =
      compressedTable (Syn.shift F) (Syn.shift m)
        (mixed (Syn.shift Q) (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d))
        (Syn.shift h) (Syn.shift k) (Syn.shift d + Syn.shift d) (Syn.shift d_out) := by
    rw [show Syn.shift (compressedTable F m (mixed Q B_Q X_Q h r k d) h k (d + d) d_out) =
        compressedTable (Syn.shift F) (Syn.shift m) (Syn.shift (mixed Q B_Q X_Q h r k d))
          (Syn.shift h) (Syn.shift k) (Syn.shift (d + d)) (Syn.shift d_out) from
        subst_compressedTable (fun i => var i.succ) _ _ _ _ _ _ _,
      show Syn.shift (mixed Q B_Q X_Q h r k d) =
        mixed (Syn.shift Q) (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift d) from
        subst_mixed (fun i => var i.succ) _ _ _ _ _ _ _,
      show Syn.shift (d + d) = Syn.shift d + Syn.shift d from
        PTm.subst_add (fun i => var i.succ) d d]
  rw [eP, eQ]
  ipra_enter [hlt, hp] with [hm, hrk]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (compressedMixedProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hrk.wk (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (compressedMixedProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hrk.wk (row.andE₂.wk.impE Prf.hyp0)))

/-- 11. Convert `compressedGraphGramChecks` into `compressedMixedGramChecks`, discharging
`integralRect` automatically via `RationalGraphColumns.spec`. -/
theorem compressedGraphGramChecks_to_compressedMixed (a E_I : ZB) (c : PTm 1) (u_D w_P w_Q : ZT 2)
    (r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc N x : PTm n)
    (src : Γ ⊢[PRAAx] compressedGraphGramChecks a E_I c u_D w_P w_Q r F m P Q W_P L_P W_Q L_Q X_P X_Q h k d d_out S_sc N x) :
    Γ ⊢[PRAAx] compressedMixedGramChecks a E_I c u_D w_P w_Q r F m P Q
      (S W_P L_P r) (S W_Q L_Q r) X_P X_Q h k d d_out S_sc N x := by
  unfold compressedMixedGramChecks compressedMixedNetRow
  have eP : Syn.shift (S W_P L_P r) = S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r) :=
    subst_S (fun i => var i.succ) W_P L_P r
  have eQ : Syn.shift (S W_Q L_Q r) = S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r) :=
    subst_S (fun i => var i.succ) W_Q L_Q r
  rw [eP, eQ]
  ipra_enter [hlt, hp]
  have hrow := (src.allOpen.wk.wk.impE hlt).impE hp
  have hBP := integral_of_integer hp (spec (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r)).andE₁
  have hBQ := integral_of_integer hp (spec (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r)).andE₁
  refine .andI (.impI (.impI ?_)) (.impI (.impI ?_))
  · have t := (hrow.andE₁.wk.impE Prf.hyp0).wk.impE Prf.hyp0
    exact .andI t.andE₁ (.andI t.andE₂.andE₁ (.andI hBP.wk.wk
      (.andI t.andE₂.andE₂.andE₁ (.andI hBQ.wk.wk t.andE₂.andE₂.andE₂))))
  · have t := (hrow.andE₂.wk.impE Prf.hyp0).wk.impE Prf.hyp0
    exact .andI t.andE₁ (.andI t.andE₂.andE₁ (.andI hBP.wk.wk
      (.andI t.andE₂.andE₂.andE₁ (.andI hBQ.wk.wk t.andE₂.andE₂.andE₂))))

#print axioms fits_compressed
#print axioms fitsTail_compressed
#print axioms shortFitsTable_compressed
#print axioms columns_compressed
#print axioms weightedGramPrice_compressed
#print axioms compressedShortProbe_to_columnShift
#print axioms compressedShortGramChecks_to_columnShift
#print axioms compressedMixedTest_to_weightedGramPrice
#print axioms compressedMixedProbe_to_columnShift
#print axioms compressedMixedGramChecks_to_columnShift
#print axioms compressedGraphGramChecks_to_compressedMixed

end LeanProofs.IPRA.Analysis.CompressedTableCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` bridges (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates
  (compressedGraphGramChecks_to_compressedMixed
   compressedMixedGramChecks_to_columnShift
   compressedShortGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns (S)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (compressedTable)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Entrywise Horner-compress `left` and `right` modulo `modulus` to degree `d_out`. -/
def withCompressedTables (a : CorrectedGramData n) (d_out : PTm n) :
    CorrectedGramData n :=
  { a with
    left := compressedTable a.modulus a.degree a.left a.rowCount a.columnCount a.entryDegree d_out
    right := compressedTable a.modulus a.degree a.right a.rowCount a.columnCount a.entryDegree d_out
    entryDegree := d_out }

/-- Mixed right-changed tables compressed back down to degree `d_out`. -/
def withCompressedMixedTables (a : CorrectedGramData n)
    (B_P B_Q X_P X_Q r d_out : PTm n) : CorrectedGramData n :=
  (a.withMixedTables B_P B_Q X_P X_Q r).withCompressedTables d_out

/-- Graph-basis mixed tables compressed back down to degree `d_out`. -/
def withCompressedGraphTables (a : CorrectedGramData n)
    (W_P L_P W_Q L_Q X_P X_Q r d_out : PTm n) : CorrectedGramData n :=
  (a.withGraphMixedTables W_P L_P W_Q L_Q X_P X_Q r).withCompressedTables d_out

/-- Compressed short-column Gram certificate on `a`. -/
def compressedShortGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (u_D : ZT 2) (r d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates.compressedShortGramChecks
    a_zb E_I c u_D r a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree d_out S_sc N x

/-- Compressed mixed right-changed Gram certificate on `a`. -/
def compressedMixedGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (B_P B_Q X_P X_Q : PTm n) (u_D w_P w_Q : ZT 2) (r d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates.compressedMixedGramChecks
    a_zb E_I c u_D w_P w_Q r a.modulus a.degree a.left a.right B_P B_Q X_P X_Q
    a.rowCount a.columnCount a.entryDegree d_out S_sc N x

/-- Graph-basis compressed mixed Gram certificate on `a`. -/
def compressedGraphGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (W_P L_P W_Q L_Q X_P X_Q : PTm n) (u_D w_P w_Q : ZT 2) (r d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates.compressedGraphGramChecks
    a_zb E_I c u_D w_P w_Q r a.modulus a.degree a.left a.right W_P L_P W_Q L_Q X_P X_Q
    a.rowCount a.columnCount a.entryDegree d_out S_sc N x

/-- 1. Joint `nonzero` and `signedBounds` for compressed short-column tables with prescribed scalars. -/
theorem compressedShort_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (r d_out S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withCompressedTables d_out).fullRankOf
      (a.withCompressedTables d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.compressedShortGramChecks a_zb (fees I_zb one a.degree) S_sc
      u_D r d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withCompressedTables d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withCompressedTables d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_Z (var 0) N)
    (compressedShortGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount
      a.entryDegree d_out S_sc N (var 0) hm hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 2. Joint `nonzero` and `signedBounds` for compressed mixed tables with prescribed scalars. -/
theorem compressedMixed_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (B_P B_Q X_P X_Q r d_out S_sc N C : PTm 1) (u_D w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).fullRankOf
      (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.compressedMixedGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q X_P X_Q u_D w_P w_Q r d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_Z (var 0) N)
    (compressedMixedGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D w_P w_Q
      r a.modulus a.degree a.left a.right B_P B_Q X_P X_Q a.rowCount a.columnCount
      a.entryDegree d_out S_sc N (var 0) hm hr hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 3. Graph-basis compressed mixed specialization (no `integralRect` hypotheses). -/
theorem compressedGraph_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (W_P L_P W_Q L_Q X_P X_Q r d_out S_sc N C : PTm 1) (u_D w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withCompressedGraphTables W_P L_P W_Q L_Q X_P X_Q r d_out).fullRankOf
      (a.withCompressedGraphTables W_P L_P W_Q L_Q X_P X_Q r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.compressedGraphGramChecks a_zb (fees I_zb one a.degree) S_sc
      W_P L_P W_Q L_Q X_P X_Q u_D w_P w_Q r d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withCompressedGraphTables W_P L_P W_Q L_Q X_P X_Q r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree :=
  a.compressedMixed_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb f_G f_Z
    (S W_P L_P r) (S W_Q L_Q r) X_P X_Q r d_out S_sc N C u_D w_P w_Q
    hN hm hr hD_rk
    (compressedGraphGramChecks_to_compressedMixed a_zb (fees I_zb one a.degree) S_sc u_D w_P w_Q
      r a.modulus a.degree a.left a.right W_P L_P W_Q L_Q X_P X_Q a.rowCount a.columnCount
      a.entryDegree d_out S_sc N (var 0) hD_chk)
    hG_chk hZ_chk

/-- 4. Exact-fee `S = one` graph-basis compressed specialization (no `integralRect` or scalar checks). -/
theorem compressedGraph_and_exactPrescribed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (W_P L_P W_Q L_Q X_P X_Q r d_out N C : PTm 1) (u_D w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withCompressedGraphTables W_P L_P W_Q L_Q X_P X_Q r d_out).fullRankOf
      (a.withCompressedGraphTables W_P L_P W_Q L_Q X_P X_Q r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.compressedGraphGramChecks a_zb (fees I_zb one a.degree) one
      W_P L_P W_Q L_Q X_P X_Q u_D w_P w_Q r d_out one N (var 0)) :
    let fm := a.withCompressedGraphTables W_P L_P W_Q L_Q X_P X_Q r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.compressedGraph_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree))
    W_P L_P W_Q L_Q X_P X_Q r d_out one N C u_D w_P w_Q
    hN hm hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 5. All three factor `norms` for compressed mixed tables with prescribed scalars. -/
theorem compressedMixedPrescribed_norms_of_strict (a : CorrectedGramData n)
    (B_P B_Q X_P X_Q : PTm n) (d_out : PTm n) (f_G f_Z : ZT 2)
    (x N r D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).prescribedScalars_norms_of_strict f_G f_Z x N r D b
    W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 6. Logarithmic bound for compressed mixed tables with prescribed scalars. -/
theorem compressedMixedPrescribed_log_of_strict (a : CorrectedGramData n)
    (B_P B_Q X_P X_Q : PTm n) (d_out : PTm n) (f_G f_Z : ZT 2)
    (x N r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).fullRankOf
      (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withCompressedMixedTables B_P B_Q X_P X_Q r d_out).prescribedScalars_log_of_strict f_G f_Z x N r P D b
    W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

#print axioms compressedShort_and_prescribedScalars_settled_at
#print axioms compressedMixed_and_prescribedScalars_settled_at
#print axioms compressedGraph_and_prescribedScalars_settled_at
#print axioms compressedGraph_and_exactPrescribed_settled_at
#print axioms compressedMixedPrescribed_norms_of_strict
#print axioms compressedMixedPrescribed_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
