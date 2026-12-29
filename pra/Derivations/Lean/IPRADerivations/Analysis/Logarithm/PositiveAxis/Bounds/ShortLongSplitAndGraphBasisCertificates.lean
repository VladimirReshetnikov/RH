import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.BinaryAddressedTableCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedShort
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGraph
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedNormalization
import IPRADerivations.Analysis.Polynomials.Products.RationalChangedFilling
import IPRADerivations.Foundations.ShortLongSplitRankBudgets

/-! # Direct short/long split-rank, slice-map graph-basis, and normalization certificates

Zero-`GRH` module at arbitrary arity `n` extending
`BinaryAddressedTableCertificates` and `MonicNormPlaceAndRootProductCertificates`
with:
1. Direct short/long split-rank Gram certificates (`integralTail`, `shortLongTest`,
   `shortLongProbe`, `shortLongGramChecks`) directly on untransformed tables
   `(P, Q)` via `RationalWeightedShort.checked` — zero `withScaledSplitTables`,
   zero `(B_P, B_Q, G_aux, m_G, d_out, v_P, v_Q, f_aux, g_G)`.
2. `fitsTail` bridges for `RationalGraphColumns.{graph_of_maps,weighted_graph}`.
3. `fits` bridges for `RationalConstantTranspose.weighted_changed_row`,
   `RationalWeightedLocal.normalized_coefficients`, and
   `RationalWeightedLocal.padded_normalized`.

Structured into two namespaces matching Waves 25–47:
1. `LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates
  (weightedTail_to_fitsTail)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTail_to_weightedTail)
open _root_.LeanProofs.IPRA.Analysis.RationalConstantTranspose
  (linearRow weighted_changed_row)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S changeTable graph_of_maps sliceMaps weighted_graph)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (weightedTail weighted_at subst_weightedTail)
open _root_.LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding
  (leftPad normalized)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero ratio subst_nonzero subst_value value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits normalized_coefficients padded_normalized product_value)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedShort
  (check checked matrix row)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: `integralTail`, `shortLongTest`, `shortLongProbe`, `shortLongGramChecks`
-- ============================================================================

/-- Rowwise integrality check on columns `[k, l)` of polynomial table `A`. -/
def integralTailRow (p A k l d t : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift k) (var 0) ⟶
    coefficients (Syn.shift p) (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d)))

/-- Matrixwide integrality check on rows `[0, h)` and columns `[k, l)` of `A`. -/
def integralTail (p A h k l d : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    integralTailRow (Syn.shift p) (Syn.shift A) (Syn.shift k) (Syn.shift l) (Syn.shift d) (var 0))

ipra_subst integralTailRow
  [subst_lt, subst_le, subst_coefficients, subst_cell, Syn.subst_shift, Syn.shift_subst]
ipra_subst integralTail
  [subst_lt, subst_integralTailRow, Syn.subst_shift, Syn.shift_subst]

/-- Direct short/long split-rank Gram test on untransformed `(P, Q)`. -/
def shortLongTest (p r F m P Q h k d S_sc : PTm n) (u g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p P h zero r d u ⋏
  integralTail p P h r k d ⋏
  fitsTail p Q h zero r d u ⋏
  integralTail p Q h r k d ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

/-- Direct short/long split-rank Gram probe on untransformed `(P, Q)`. -/
def shortLongProbe (p r F m P Q h k d S_sc : PTm n) (u g : ZT n) : Fm PTm n :=
  gramException p F m P Q h k d g ⟶ shortLongTest p r F m P Q h k d S_sc u g

def shortLongNetRow (a E_I : ZB) (c_sc : PTm 1)
    (p r F m P Q h k d S_sc N x : PTm n) (u : ZT n) : Fm PTm n :=
  (lt p N ⟶ shortLongProbe p r F m P Q h k d S_sc u (gramNetExponent a E_I c_sc p x)) ⋏
  (le N p ⟶ shortLongProbe p r F m P Q h k d S_sc u (ZT.ofNat zero))

/-- Global prime-bounded direct short/long split-rank Gram certificate on `(P, Q)`. -/
def shortLongGramChecks (a E_I : ZB) (c_sc : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d))) ⟶
    prime (var 0) ⟶
    shortLongNetRow a E_I c_sc (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift h) (Syn.shift k) (Syn.shift d)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Entry elimination for `integralTail`. -/
theorem integralTail_at (p A h k l d i j : PTm n)
    (src : Γ ⊢[PRAAx] integralTail p A h k l d)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j l) (hlo : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] coefficients p (cell A i j) (succ d) := by
  ipra_specialize src at i as row with [hi] using [integralTail, subst_integralTailRow]
  ipra_elim row at j with [hj, hlo] using [integralTailRow, subst_coefficients, subst_cell]

/-- 2. Combine `weightedTail` on `[0, r)` and `integralTail` on `[r, k)` into `RationalWeightedShort.matrix`. -/
theorem shortLong_to_matrix (p q r A h k d : PTm n)
    (hshort : Γ ⊢[PRAAx] weightedTail p q A h zero r d)
    (hlong : Γ ⊢[PRAAx] integralTail p A h r k d) :
    Γ ⊢[PRAAx] matrix p q r A h k d := by
  unfold matrix row check
  ipra_enter [hi, hj] with [hshort, hlong]
    using [subst_weightedTail, subst_integralTail, subst_cell,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients,
      subst_coefficients]
  exact .andI
    (.impI (weighted_at hshort.wk hi.wk Prf.hyp0 (zero_le _)))
    (.impI (integralTail_at _ _ _ _ _ _ _ _ hlong.wk hi.wk hj.wk Prf.hyp0))

/-- 3. Combine `fitsTail` on `[0, r)` and `integralTail` on `[r, k)` into `RationalWeightedGram.columns`. -/
theorem shortLong_to_columns (p r A h k d : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hshort : Γ ⊢[PRAAx] fitsTail p A h zero r d u)
    (hlong : Γ ⊢[PRAAx] integralTail p A h r k d) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r A h k d :=
  checked p (ratio p u.pos u.neg) r A h k d hp
    (shortLong_to_matrix p (ratio p u.pos u.neg) r A h k d
      (fitsTail_to_weightedTail p A h zero r d u hp hshort) hlong)

/-- 4. Convert `shortLongTest` into `RationalWeightedGramPrice.test`. -/
theorem shortLongTest_to_weightedGramPrice (p r F m P Q h k d S_sc : PTm n) (u g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] shortLongTest p r F m P Q h k d S_sc u g) :
    Γ ⊢[PRAAx] test p r F m P Q h k d S_sc u g := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hPs := r1.andE₁
  have r2 := r1.andE₂
  have hPl := r2.andE₁
  have r3 := r2.andE₂
  have hQs := r3.andE₁
  have r4 := r3.andE₂
  have hQl := r4.andE₁
  have hsh := r4.andE₂
  exact .andI
    (.andI hF (.andI (shortLong_to_columns p r P h k d u hp hPs hPl)
      (shortLong_to_columns p r Q h k d u hp hQs hQl)))
    hsh

/-- 5. Convert `shortLongProbe` into `columnShiftProbe`. -/
theorem shortLongProbe_to_columnShift (p r F m P Q h k d S_sc : PTm n) (u g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] shortLongProbe p r F m P Q h k d S_sc u g) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m P Q h k d S_sc u g :=
  .impI (shortLongTest_to_weightedGramPrice p r F m P Q h k d S_sc u g
    hp.wk (src.wk.impE Prf.hyp0))

/-- 6. Convert `shortLongGramChecks` into `columnShiftGramChecks`. -/
theorem shortLongGramChecks_to_columnShift (a E_I : ZB) (c_sc : PTm 1) (u_D : ZT 2)
    (r F m P Q h k d S_sc N x : PTm n)
    (src : Γ ⊢[PRAAx] shortLongGramChecks a E_I c_sc u_D r F m P Q h k d S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c_sc u_D r F m P Q h k d S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  ipra_enter [hlt, hp]
  have r_cur := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (shortLongProbe_to_columnShift (var 0) _ _ _ _ _ _ _ _ _ _ _
      hp.wk (r_cur.andE₁.wk.impE Prf.hyp0)))
    (.impI (shortLongProbe_to_columnShift (var 0) _ _ _ _ _ _ _ _ _ _ _
      hp.wk (r_cur.andE₂.wk.impE Prf.hyp0)))

/-- 7. Lift `sliceMaps` directly to `fitsTail` on a graph-basis right change. -/
theorem graph_of_maps_fitsTail (p A E W h L r d : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (maps : Γ ⊢[PRAAx] sliceMaps p (ratio p u.pos u.neg) A E W h L r d) :
    Γ ⊢[PRAAx] fitsTail p (changeTable A (S W L r) h r r d) h zero r d u :=
  weightedTail_to_fitsTail p (ratio p u.pos u.neg) _ h zero r d u hp
    (value_ratio p u.pos u.neg hp) (graph_of_maps hp maps)

/-- 8. Preserve `fitsTail` under an integral graph-basis right change `S W L r`. -/
theorem weighted_graph_fitsTail (W L p A h r d : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] fitsTail p A h zero r d u) :
    Γ ⊢[PRAAx] fitsTail p (changeTable A (S W L r) h r r d) h zero r d u :=
  weightedTail_to_fitsTail p (ratio p u.pos u.neg) _ h zero r d u hp
    (value_ratio p u.pos u.neg hp)
    (weighted_graph W L hp (fitsTail_to_weightedTail p A h zero r d u hp src))

/-- 9. Bound a single entry of a constant left-factor and right-changed polynomial table via `weighted_changed_row`. -/
theorem weighted_changed_filling_fits (p A F_mat D B h b N_f k l i r_idx j d : PTm n)
    (u_f v_d : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p u_f.pos u_f.neg) F_mat b N_f) b N_f)
    (hi : Γ ⊢[PRAAx] lt i h) (hr : Γ ⊢[PRAAx] lt r_idx b) (hj : Γ ⊢[PRAAx] lt j l)
    (hrow : Γ ⊢[PRAAx] linearRow A F_mat D d b N_f k i r_idx)
    (hcols : Γ ⊢[PRAAx] fitsTail p (changeTable D B N_f k l d) N_f zero l d v_d) :
    Γ ⊢[PRAAx] fits p (cell (changeTable A B h k l (d + d)) i j) (succ (d + d)) (u_f + v_d) := by
  have wrow := weighted_changed_row hp hf hi hr hj hrow
    (fitsTail_to_weightedTail p _ N_f zero l d v_d hp hcols)
  have pv := product_value hp (value_ratio p u_f.pos u_f.neg hp) (value_ratio p v_d.pos v_d.neg hp)
  exact (coefficients_iff_exponent _ _ hp pv).iffMp wrow

/-- 10. Preserve `fits` under rational coefficient normalization `normalized F m`. -/
theorem normalized_fits (p F m : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] fits p F m u) :
    Γ ⊢[PRAAx] fits p (normalized F m) m u :=
  (coefficients_iff_exponent _ _ hp (value_ratio p u.pos u.neg hp)).iffMp
    (normalized_coefficients ((coefficients_iff_exponent _ _ hp (value_ratio p u.pos u.neg hp)).iffMpr src))

/-- 11. Preserve `fits` under left-padding a normalized coefficient list by `t` zeros. -/
theorem padded_normalized_fits (p F m t : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] fits p F m u) :
    Γ ⊢[PRAAx] fits p (leftPad (normalized F m) t) (t + m) u :=
  (coefficients_iff_exponent _ _ hp (value_ratio p u.pos u.neg hp)).iffMp
    (padded_normalized t hp ((coefficients_iff_exponent _ _ hp (value_ratio p u.pos u.neg hp)).iffMpr src))

#print axioms integralTail_at
#print axioms shortLong_to_matrix
#print axioms shortLong_to_columns
#print axioms shortLongTest_to_weightedGramPrice
#print axioms shortLongProbe_to_columnShift
#print axioms shortLongGramChecks_to_columnShift
#print axioms graph_of_maps_fitsTail
#print axioms weighted_graph_fitsTail
#print axioms weighted_changed_filling_fits
#print axioms normalized_fits
#print axioms padded_normalized_fits

end LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems, directly on `a`!)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct
  (rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.MonicFamilyAndProductRatioScalarCertificates
  (productRatio productRatioScalarChecks productRatioScalarChecks_to_scalarValChecks
   productRatio_nonzero)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates
  (monicBasisComparisonChecks monicBasisComparisonChecks_to_scalarValChecks
   monicComparisonChecks monicComparisonChecks_to_scalarValChecks
   monicPlaceBudgetChecks monicPlaceBudgetChecks_to_scalarValChecks
   norm_bounded_of_rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (embeddedMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open _root_.LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates
  (shortLongGramChecks shortLongGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Direct short/long split-rank Gram certificate on untransformed `a : CorrectedGramData n`. -/
def shortLongGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c_sc : PTm 1)
    (u_D : ZT 2) (r S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.ShortLongSplitAndGraphBasisCertificates.shortLongGramChecks
    a_zb E_I c_sc u_D r a.modulus a.degree a.left a.right a.rowCount a.columnCount
    a.entryDegree S_sc N x

/-- 12. Direct `nonzero` and `signedBounds` on `a.withMonicNormScalars` with place-budget certificates. -/
theorem shortLong_and_monicPlaceBudget_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (B_G_bd B_Z_bd : ZT 2)
    (A_G A'_G C_G C'_G E_G L_G N_G_pl A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z_pl : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicPlaceBudgetChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G E_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicPlaceBudgetChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (monicPlaceBudgetChecks_to_scalarValChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G E_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (monicPlaceBudgetChecks_to_scalarValChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 13. Direct `nonzero` and `signedBounds` on `a.withMonicNormScalars` with direct comparisons. -/
theorem shortLong_and_monicComparison_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (B_G_cmp B_Z_cmp : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicComparisonChecks (fees G_zb one a.degree) B_G_cmp F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicComparisonChecks (fees Z_zb one a.degree) B_Z_cmp F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (monicComparisonChecks_to_scalarValChecks (fees G_zb one a.degree) B_G_cmp F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (monicComparisonChecks_to_scalarValChecks (fees Z_zb one a.degree) B_Z_cmp F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 14. Direct `nonzero` and `signedBounds` on `a.withMonicNormScalars` with basis-change comparisons. -/
theorem shortLong_and_monicBasisComparison_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (D_G E_G D_Z E_Z : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicBasisComparisonChecks (fees G_zb one a.degree) D_G E_G F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicBasisComparisonChecks (fees Z_zb one a.degree) D_Z E_Z F_Z G_Z S_sc d_Z_n N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n) r S_sc N C u_D hN hm hr hD_rk hqG_nz hqZ_nz
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (monicBasisComparisonChecks_to_scalarValChecks (fees G_zb one a.degree) D_G E_G F_G G_G S_sc d_G_n N (var 0) hG_chk)
    (monicBasisComparisonChecks_to_scalarValChecks (fees Z_zb one a.degree) D_Z E_Z F_Z G_Z S_sc d_Z_n N (var 0) hZ_chk)

/-- 15. Direct `nonzero` and `signedBounds` on `a.withProductRatioScalars` via `shortLongGramChecks`. -/
theorem shortLong_and_productRatio_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb R_G R_Z : ZB)
    (f_G_pr g_G_pr h_G f_Z_pr g_Z_pr h_Z : PTm 2)
    (a_G b_G N_G x_G y_G u_G z_G a_Z b_Z N_Z x_Z y_Z u_Z z_Z : PTm 1)
    (r S_sc N C : PTm 1) (u_D : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hD_chk : Δ ⊢[PRAAx] a.shortLongGramChecks a_zb (fees I_zb one a.degree) S_sc u_D r S_sc N (var 0))
    (haG : Δ ⊢[PRAAx] nonzero a_G) (hbG : Δ ⊢[PRAAx] nonzero b_G)
    (eaG : Δ ⊢[PRAAx] rationalEq a_G (product f_G_pr N_G x_G))
    (ebG : Δ ⊢[PRAAx] rationalEq b_G (product g_G_pr N_G y_G))
    (hhG : Δ ⊢[PRAAx] regular h_G N_G u_G)
    (hG_chk : Δ ⊢[PRAAx] productRatioScalarChecks (fees G_zb one a.degree) R_G
      f_G_pr g_G_pr h_G a_G b_G N_G S_sc x_G y_G u_G z_G N (var 0))
    (haZ : Δ ⊢[PRAAx] nonzero a_Z) (hbZ : Δ ⊢[PRAAx] nonzero b_Z)
    (eaZ : Δ ⊢[PRAAx] rationalEq a_Z (product f_Z_pr N_Z x_Z))
    (ebZ : Δ ⊢[PRAAx] rationalEq b_Z (product g_Z_pr N_Z y_Z))
    (hhZ : Δ ⊢[PRAAx] regular h_Z N_Z u_Z)
    (hZ_chk : Δ ⊢[PRAAx] productRatioScalarChecks (fees Z_zb one a.degree) R_Z
      f_Z_pr g_Z_pr h_Z a_Z b_Z N_Z S_sc x_Z y_Z u_Z z_Z N (var 0)) :
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (a.auxiliary r))) one a.degree
    let fc := a.withProductRatioScalars h_G h_Z a_G b_G N_G u_G a_Z b_Z N_Z u_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc a.degree :=
  a.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (productRatio h_G a_G b_G N_G u_G) (productRatio h_Z a_Z b_Z N_Z u_Z)
    r S_sc N C u_D hN hm hr hD_rk
    (productRatio_nonzero h_G a_G b_G N_G u_G haG hbG hhG)
    (productRatio_nonzero h_Z a_Z b_Z N_Z u_Z haZ hbZ hhZ)
    (shortLongGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D
      r a.modulus a.degree a.left a.right a.rowCount a.columnCount a.entryDegree S_sc N (var 0) hD_chk)
    (productRatioScalarChecks_to_scalarValChecks (fees G_zb one a.degree) R_G f_G_pr g_G_pr h_G
      a_G b_G N_G S_sc x_G y_G u_G z_G N (var 0) haG hbG eaG ebG hhG hG_chk)
    (productRatioScalarChecks_to_scalarValChecks (fees Z_zb one a.degree) R_Z f_Z_pr g_Z_pr h_Z
      a_Z b_Z N_Z S_sc x_Z y_Z u_Z z_Z N (var 0) haZ hbZ eaZ ebZ hhZ hZ_chk)

/-- 16. Direct all-factor `norms` on `a.withMonicNormScalars` from characteristic root-product bounds. -/
theorem direct_monicNorm_norms_of_rootProducts (a : CorrectedGramData n)
    (r D F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (hdG : Γ ⊢[PRAAx] le one d_G_n) (hdZ : Γ ⊢[PRAAx] le one d_Z_n)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (haG : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_G G_G d_G_n) d_G_n
      (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (haZ : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_Z G_Z d_Z_n) d_Z_n
      (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_bounded_of_rootProductBounds F_G G_G d_G_n _ _ K_G hdG hVG haG)
    (norm_bounded_of_rootProductBounds F_Z G_Z d_Z_n _ _ K_Z hdZ hVZ haZ)

/-- 17. Direct logarithmic bound on `a.withMonicNormScalars` from characteristic root-product bounds. -/
theorem direct_monicNorm_log_of_rootProducts (a : CorrectedGramData n)
    (r P D F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z : PTm n)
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
    (haG : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_G G_G d_G_n) d_G_n
      (toGramRates b D (a.auxiliary r)).gammaNum
      (toGramRates b D (a.auxiliary r)).gammaDen K_G)
    (haZ : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_Z G_Z d_Z_n) d_Z_n
      (toGramRates b D (a.auxiliary r)).volumeNum
      (toGramRates b D (a.auxiliary r)).volumeDen K_Z) :
    Γ ⊢[PRAAx] logBound ((a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hqG_nz hqZ_nz hD_rk
    (norm_bounded_of_rootProductBounds F_G G_G d_G_n _ _ K_G hdG hVG haG)
    (norm_bounded_of_rootProductBounds F_Z G_Z d_Z_n _ _ K_Z hdZ hVZ haZ)

#print axioms shortLong_and_monicPlaceBudget_settled_at
#print axioms shortLong_and_monicComparison_settled_at
#print axioms shortLong_and_monicBasisComparison_settled_at
#print axioms shortLong_and_productRatio_settled_at
#print axioms direct_monicNorm_norms_of_rootProducts
#print axioms direct_monicNorm_log_of_rootProducts

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
