import IPRADerivations.Foundations.PrefixShiftAndFrameBudgets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CompressedTableCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalCompression
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMeasuredSlices

/-! # Diagonal-prefix scaling and measured frame-slice Gram certificates

Zero-`GRH` module at arbitrary arity `n` extending
`CompressedTableCertificates` with diagonal-prefix column scaling
(`RationalPolynomialDiagonal.compressedPrefix`) and measured frame-slice
reduction (`RationalGraphColumns.measured_slices` + `graph_of_maps`):
1. Defines `prefixMixed F m A Y B X h r k e d d_out`, combining
   `compressedPrefix`, `mixed`, and `compressedTable` with a single
   `ipra_subst prefixMixed` lemma.
2. Converts split valuation-floor checks (`u - v_P`, `v_P`, `u - v_Q`, `v_Q`)
   directly into `RationalWeightedGram.columns` and
   `RationalWeightedGramPrice.test`, and provides a measured-frame graph-basis
   transport (`measured_graph_short`, `measured_graph_prefix_columns`).
3. Bridges directly into `CorrectedGramData.withPrefixMixedTables`,
   prescribed scalars, exact-fee `S = one` cancellation, and the
   `d_mid = pred a.degree` specialization.

Structured into two namespaces matching Waves 25–39:
1. `LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates
  (columns_compressed)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms
  (cell subst_cell)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTail_to_weightedTail fits_neg_to_weighted_reciprocal fits_to_weighted_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision
  (divide multiply_reciprocal_right reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalFullRankSolver (fullColumns)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S changeTable graph_of_maps measured_slices onFrame response weighted_graph)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (auxiliary auxiliary_of_weights subst_weightedTail weightedTail weighted_at)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (integralRect matEq matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns
  (mixed mixed_columns subst_mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
  (compressedPrefix compressed_change compressed_tail subst_compressedPrefix)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero ratio subst_nonzero subst_value value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (compressedTable subst_compressedTable)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits quotient_value)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weightedTail_eq_value (p a b A h k l e : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) z)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) z)
    (src : Γ ⊢[PRAAx] weightedTail p a A h k l e) :
    Γ ⊢[PRAAx] weightedTail p b A h k l e := by
  unfold weightedTail _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.weightedRow
  ipra_enter [ht, hi, hj] with [hp, ha, hb, src]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_nonzero, subst_value, subst_weightedTail,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients, subst_cell]
  have h0 := weighted_at src ht hi hj
  exact (coefficients_iff_exponent _ _ hp hb).iffMpr
    ((coefficients_iff_exponent _ _ hp ha).iffMp h0)

-- ============================================================================
-- Definitions: `prefixMixed` and split-shift Gram checks
-- ============================================================================

/-- Apply diagonal-prefix scaling, mixed right change, and Horner compression to `d_out`. -/
def prefixMixed (F m A Y B X h r k e d d_out : PTm n) : PTm n :=
  compressedTable F m (mixed (compressedPrefix F m A Y h r k e d) B X h r k d) h k (d + d) d_out

ipra_subst prefixMixed [subst_compressedTable, subst_mixed, subst_compressedPrefix]

def prefixMixedTest (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p (changeTable P B_P h r r e) h zero r e (u - v_P) ⋏
  fits p Y_P (succ d) v_P ⋏
  fitsTail p (changeTable Q B_Q h r r e) h zero r e (u - v_Q) ⋏
  fits p Y_Q (succ d) v_Q ⋏
  fitsTail p P h r k e w_P ⋏
  fits p X_P (succ d) (-w_P) ⋏
  fitsTail p Q h r k e w_Q ⋏
  fits p X_Q (succ d) (-w_Q) ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

def prefixMixedProbe (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n) : Fm PTm n :=
  gramException p F m
    (prefixMixed F m P Y_P B_P X_P h r k e d d_out)
    (prefixMixed F m Q Y_Q B_Q X_Q h r k e d d_out)
    h k d_out g ⟶
    prefixMixedTest p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d S_sc u v_P v_Q w_P w_Q g

def prefixMixedNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc N x : PTm n)
    (u v_P v_Q w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ prefixMixedProbe p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc
    u v_P v_Q w_P w_Q (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ prefixMixedProbe p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc
    u v_P v_Q w_P w_Q (ZT.ofNat zero))

/-- Diagonal-prefix scaled, mixed right-changed, Horner-compressed Gram certificate. -/
def prefixMixedGramChecks (a E_I : ZB) (c : PTm 1) (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (prefixMixed (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (prefixMixed (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    prefixMixedNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift Y_P) (Syn.shift Y_Q)
      (Syn.shift B_P) (Syn.shift B_Q) (Syn.shift X_P) (Syn.shift X_Q)
      (Syn.shift h) (Syn.shift k) (Syn.shift e) (Syn.shift d) (Syn.shift d_out)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (v_P.subst ![var 0, Syn.shift x])
      (v_Q.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Convert `fits p C H (u - v)` into weighted integrality against `ratio u / ratio v`. -/
theorem fits_to_weighted_divide (p C H : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fits p C H (u - v)) :
    Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.coefficients
      p (divide (ratio p u.pos u.neg) (ratio p v.pos v.neg)) C H :=
  (coefficients_iff_exponent C H hp
    (quotient_value hp (value_ratio p u.pos u.neg hp) (value_ratio p v.pos v.neg hp))).iffMpr h

/-- 2. Convert `fitsTail p A h k l e (u - v)` into `weightedTail` against `ratio u / ratio v`. -/
theorem fitsTail_to_weightedTail_divide (p A h k l e : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (src : Γ ⊢[PRAAx] fitsTail p A h k l e (u - v)) :
    Γ ⊢[PRAAx] weightedTail p (divide (ratio p u.pos u.neg) (ratio p v.pos v.neg)) A h k l e :=
  weightedTail_eq_value p (ratio p (u - v).pos (u - v).neg)
    (divide (ratio p u.pos u.neg) (ratio p v.pos v.neg)) A h k l e (u - v) hp
    (value_ratio p (u - v).pos (u - v).neg hp)
    (quotient_value hp (value_ratio p u.pos u.neg hp) (value_ratio p v.pos v.neg hp))
    (fitsTail_to_weightedTail p A h k l e (u - v) hp src)

/-- 3. Combine split short-column checks on `changeTable A B` and `Y` into `compressedPrefix`. -/
theorem prefix_changed_short_of_fits (p F m A Y B h r k e d : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (hrk : Γ ⊢[PRAAx] le r k)
    (hshort : Γ ⊢[PRAAx] fitsTail p (changeTable A B h r r e) h zero r e (u - v))
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable (compressedPrefix F m A Y h r k e d) B h r r d) h zero r d :=
  compressed_change hp hm hmd hf hrk (value_ratio p v.pos v.neg hp).andE₁
    (fits_to_weighted_ratio p Y (succ d) v hp hY)
    (fitsTail_to_weightedTail_divide p (changeTable A B h r r e) h zero r e u v hp hshort)

/-- 4. Auxiliary polynomial clearance survives `compressedPrefix`. -/
theorem prefix_auxiliary_of_fitsTail (p F m A Y X h r k e d : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] auxiliary p (compressedPrefix F m A Y h r k e d) X h r k d :=
  auxiliary_of_weights hp
    (multiply_reciprocal_right (ratio p w.pos w.neg) (value_ratio p w.pos w.neg hp).andE₁)
    (compressed_tail Y d hp hm hf (fitsTail_to_weightedTail p A h r k e w hp htail))
    (fits_neg_to_weighted_reciprocal p X (succ d) w hp hX)

/-- 5. Weighted Gram columns for `prefixMixed F m A Y B X h r k e d d_out`. -/
theorem prefixMixed_columns (p F m A Y B X h r k e d d_out : PTm n) (u v w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (hrk : Γ ⊢[PRAAx] le r k)
    (hshort : Γ ⊢[PRAAx] fitsTail p (changeTable A B h r r e) h zero r e (u - v))
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (prefixMixed F m A Y B X h r k e d d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (prefix_changed_short_of_fits p F m A Y B h r k e d u v hp hm hmd hf hrk hshort hY)
      (prefix_auxiliary_of_fitsTail p F m A Y X h r k e d w hp hm hf htail hX))

/-- 6. Measured frame-slice transport into a graph-changed short-column `weightedTail`. -/
theorem measured_graph_short (p q A D B₀ F_fr R H h m_fr L r e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H R m_fr L m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H m_fr L)
    (act : Γ ⊢[PRAAx] response A D B₀ h m_fr r e)
    (weight : Γ ⊢[PRAAx] onFrame p q D F_fr h m_fr e) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A (S (matMul R B₀ L m_fr r) L r) h r r e) h zero r e :=
  graph_of_maps hp (measured_slices hp full back hi act weight)

/-- 7. Weighted Gram columns for `prefixMixed` driven directly by measured frame slices. -/
theorem measured_graph_prefix_columns
    (p F m A Y D B₀ F_fr R H X h m_fr L r k e d d_out : PTm n) (u v w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H R m_fr L m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H m_fr L)
    (act : Γ ⊢[PRAAx] response A D B₀ h m_fr r e)
    (weight : Γ ⊢[PRAAx] onFrame p (divide (ratio p u.pos u.neg) (ratio p v.pos v.neg))
      D F_fr h m_fr e)
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (prefixMixed F m A Y (S (matMul R B₀ L m_fr r) L r) X h r k e d d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (compressed_change hp hm hmd hf hrk (value_ratio p v.pos v.neg hp).andE₁
        (fits_to_weighted_ratio p Y (succ d) v hp hY)
        (measured_graph_short p _ A D B₀ F_fr R H h m_fr L r e hp full back hi act weight))
      (prefix_auxiliary_of_fitsTail p F m A Y X h r k e d w hp hm hf htail hX))

/-- 8. Convert `prefixMixedTest` into `RationalWeightedGramPrice.test` on `prefixMixed`. -/
theorem prefixMixedTest_to_weightedGramPrice
    (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] prefixMixedTest p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d S_sc
      u v_P v_Q w_P w_Q g) :
    Γ ⊢[PRAAx] test p r F m
      (prefixMixed F m P Y_P B_P X_P h r k e d d_out)
      (prefixMixed F m Q Y_Q B_Q X_Q h r k e d d_out)
      h k d_out S_sc u g := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hPs := r1.andE₁
  have r2 := r1.andE₂
  have hYP := r2.andE₁
  have r3 := r2.andE₂
  have hQs := r3.andE₁
  have r4 := r3.andE₂
  have hYQ := r4.andE₁
  have r5 := r4.andE₂
  have hPt := r5.andE₁
  have r6 := r5.andE₂
  have hXP := r6.andE₁
  have r7 := r6.andE₂
  have hQt := r7.andE₁
  have r8 := r7.andE₂
  have hXQ := r8.andE₁
  have hsh := r8.andE₂
  exact .andI (.andI hF (.andI
    (prefixMixed_columns p F m P Y_P B_P X_P h r k e d d_out u v_P w_P hp hm hmd hF hrk hPs hYP hPt hXP)
    (prefixMixed_columns p F m Q Y_Q B_Q X_Q h r k e d d_out u v_Q w_Q hp hm hmd hF hrk hQs hYQ hQt hXQ))) hsh

/-- 9. Convert `prefixMixedProbe` into `columnShiftProbe` on `prefixMixed`. -/
theorem prefixMixedProbe_to_columnShift
    (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] prefixMixedProbe p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc
      u v_P v_Q w_P w_Q g) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (prefixMixed F m P Y_P B_P X_P h r k e d d_out)
      (prefixMixed F m Q Y_Q B_Q X_Q h r k e d d_out)
      h k d_out S_sc u g :=
  .impI (prefixMixedTest_to_weightedGramPrice p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc
    u v_P v_Q w_P w_Q g hp.wk hm.wk hmd.wk hrk.wk (src.wk.impE Prf.hyp0))

/-- 10. Convert `prefixMixedGramChecks` into `columnShiftGramChecks` on `prefixMixed`. -/
theorem prefixMixedGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m (succ d)) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] prefixMixedGramChecks a E_I c u_D v_P v_Q w_P w_Q
      r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h k e d d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m
      (prefixMixed F m P Y_P B_P X_P h r k e d d_out)
      (prefixMixed F m Q Y_Q B_Q X_Q h r k e d d_out)
      h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  rw [show Syn.shift (prefixMixed F m P Y_P B_P X_P h r k e d d_out) =
      prefixMixed (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out) from
      subst_prefixMixed (fun i => var i.succ) _ _ _ _ _ _ _ _ _ _ _ _,
    show Syn.shift (prefixMixed F m Q Y_Q B_Q X_Q h r k e d d_out) =
      prefixMixed (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out) from
      subst_prefixMixed (fun i => var i.succ) _ _ _ _ _ _ _ _ _ _ _ _]
  ipra_enter [hlt, hp] with [hm, hmd, hrk]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (prefixMixedProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hmd.wk hrk.wk (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (prefixMixedProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hmd.wk hrk.wk (row.andE₂.wk.impE Prf.hyp0)))

/-- 11. A graph basis change `S W L r` preserves any short-column `fitsTail` bound `z`. -/
theorem fitsTail_graph_change_of_fitsTail (p A W L h r e : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] fitsTail p A h zero r e z) :
    Γ ⊢[PRAAx] fitsTail p (changeTable A (S W L r) h r r e) h zero r e z := by
  have wg := weighted_graph W L hp (fitsTail_to_weightedTail p A h zero r e z hp src)
  unfold fitsTail _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates.fitsTailRow
  ipra_enter [ht, hi, hj] with [hp, wg]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_weightedTail, _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_fits,
      subst_cell]
  have h0 := weighted_at wg ht hi hj
  exact (coefficients_iff_exponent _ _ hp (value_ratio _ _ _ hp)).iffMp h0

#print axioms fits_to_weighted_divide
#print axioms fitsTail_to_weightedTail_divide
#print axioms prefix_changed_short_of_fits
#print axioms prefix_auxiliary_of_fitsTail
#print axioms prefixMixed_columns
#print axioms measured_graph_short
#print axioms measured_graph_prefix_columns
#print axioms prefixMixedTest_to_weightedGramPrice
#print axioms prefixMixedProbe_to_columnShift
#print axioms prefixMixedGramChecks_to_columnShift
#print axioms fitsTail_graph_change_of_fitsTail

end LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` bridges (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates
  (prefixMixed prefixMixedGramChecks_to_columnShift)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.CompressedDegreeBudgets (le_succ_pred_of_one_le)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `(left, right, entryDegree)` with prefix-scaled, mixed, Horner-compressed tables. -/
def withPrefixMixedTables (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out : PTm n) : CorrectedGramData n :=
  { a with
    left := prefixMixed a.modulus a.degree a.left Y_P B_P X_P a.rowCount r a.columnCount
      a.entryDegree d_mid d_out
    right := prefixMixed a.modulus a.degree a.right Y_Q B_Q X_Q a.rowCount r a.columnCount
      a.entryDegree d_mid d_out
    entryDegree := d_out }

/-- Prefix-scaled, mixed, Horner-compressed Gram certificate on `a`. -/
def prefixMixedGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (Y_P Y_Q B_P B_Q X_P X_Q : PTm n) (u_D v_P v_Q w_P w_Q : ZT 2)
    (r d_mid d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates.prefixMixedGramChecks
    a_zb E_I c u_D v_P v_Q w_P w_Q r a.modulus a.degree a.left a.right
    Y_P Y_Q B_P B_Q X_P X_Q a.rowCount a.columnCount a.entryDegree d_mid d_out S_sc N x

/-- 1. Joint `nonzero` and `signedBounds` for prefix-scaled mixed tables with prescribed scalars. -/
theorem prefixMixed_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out S_sc N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hmd : Δ ⊢[PRAAx] le a.degree (succ d_mid)) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).fullRankOf
      (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.prefixMixedGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q B_P B_Q X_P X_Q u_D v_P v_Q w_P w_Q r d_mid d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_Z (var 0) N)
    (prefixMixedGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q w_P w_Q
      r a.modulus a.degree a.left a.right Y_P Y_Q B_P B_Q X_P X_Q a.rowCount a.columnCount
      a.entryDegree d_mid d_out S_sc N (var 0) hm hmd hr hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 2. Exact-fee `S = one` specialization (no scalar checks needed at all). -/
theorem prefixMixed_and_exactPrescribed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hmd : Δ ⊢[PRAAx] le a.degree (succ d_mid)) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).fullRankOf
      (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.prefixMixedGramChecks a_zb (fees I_zb one a.degree) one
      Y_P Y_Q B_P B_Q X_P X_Q u_D v_P v_Q w_P w_Q r d_mid d_out one N (var 0)) :
    let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.prefixMixed_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree))
    Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out one N C u_D v_P v_Q w_P w_Q
    hN hm hmd hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 3. Nonvanishing of `((withPrefixMixedTables ...).withPrescribedScalars ...).q r`. -/
theorem prefixMixed_q_nonzero (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q : PTm n) (d_mid d_out : PTm n) (f_G f_Z : ZT 2) (x N r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).fullRankOf
      (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).D) :
    let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out
    Γ ⊢[PRAAx] nonzero ((fm.withPrescribedScalars f_G f_Z x N).q r) :=
  (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).prescribedScalars_q_nonzero
    f_G f_Z x N r hm hD_rk

/-- 4. All three factor `norms` for prefix-scaled mixed tables with prescribed scalars. -/
theorem prefixMixedPrescribed_norms_of_strict (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q : PTm n) (d_mid d_out : PTm n) (f_G f_Z : ZT 2)
    (x N r D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).prescribedScalars_norms_of_strict
    f_G f_Z x N r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 5. Logarithmic bound for prefix-scaled mixed tables with prescribed scalars. -/
theorem prefixMixedPrescribed_log_of_strict (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q : PTm n) (d_mid d_out : PTm n) (f_G f_Z : ZT 2)
    (x N r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).fullRankOf
      (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r d_mid d_out).prescribedScalars_log_of_strict
    f_G f_Z x N r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

/-- 6. Minimal intermediate degree specialization `d_mid := pred a.degree` (no `hmd` hypothesis). -/
theorem prefixMixed_predDegree_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (Y_P Y_Q B_P B_Q X_P X_Q r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r (pred a.degree) d_out).fullRankOf
      (a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r (pred a.degree) d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.prefixMixedGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q B_P B_Q X_P X_Q u_D v_P v_Q w_P w_Q r (pred a.degree) d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withPrefixMixedTables Y_P Y_Q B_P B_Q X_P X_Q r (pred a.degree) d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree :=
  a.prefixMixed_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb f_G f_Z
    Y_P Y_Q B_P B_Q X_P X_Q r (pred a.degree) d_out S_sc N C u_D v_P v_Q w_P w_Q
    hN hm (le_succ_pred_of_one_le a.degree hm) hr hD_rk hD_chk hG_chk hZ_chk

#print axioms prefixMixed_and_prescribedScalars_settled_at
#print axioms prefixMixed_and_exactPrescribed_settled_at
#print axioms prefixMixed_q_nonzero
#print axioms prefixMixedPrescribed_norms_of_strict
#print axioms prefixMixedPrescribed_log_of_strict
#print axioms prefixMixed_predDegree_settled_at

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
