import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.PrefixScaledTableCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalCorrection
import IPRADerivations.Foundations.DiagonalSplitAndCorrectionBudgets

/-! # Partial-prefix diagonal-correction and graph/predDegree Gram certificates

Zero-`GRH` module at arbitrary arity `n` extending
`PrefixScaledTableCertificates` with partial-prefix diagonal corrections
(`RationalPolynomialDiagonal.weighted_diagonal_change`, `weighted_first_change`,
and `weighted_product_tail`):
1. Defines `compressedDiag` and `diagCorrMixed`, applying a diagonal multiplier
   `Y` only to the first `t` columns of the compressed input table before a
   right change `B`, auxiliary tail `X`, and Horner compression to `d_out`.
2. Converts split valuation-floor checks (`u` on the unchanged `changeTable`,
   `v ≥ 0` on `Y`, and `u - v` on only the first `t` raw columns) directly into
   `RationalWeightedGram.columns`, `RationalWeightedGramPrice.test`, and
   `columnShiftGramChecks`, with graph-basis variants (`graphDiagCorr*`)
   discharging `integralRect` automatically via `RationalGraphColumns.spec`.
3. Bridges directly into `CorrectedGramData.withDiagCorrTables`,
   `withGraphDiagCorrTables`, `graphDiagCorr_predDegree_settled_at`, and
   `graphDiagCorr_exact_predDegree_settled_at` (eliminating `integralRect`,
   `hmd`, `hG_chk`, and `hZ_chk`).

Structured into two namespaces matching Waves 25–40:
1. `LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (7 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates
  (columns_compressed)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTail_to_weightedTail fits_neg_to_weighted_reciprocal fits_to_weighted_ratio)
open _root_.LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates
  (fitsTail_to_weightedTail_divide)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision
  (multiply_reciprocal_right reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S changeTable spec subst_S weighted_compressed_change)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integral_of_integer)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients integer subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (auxiliary auxiliary_of_weights weightedTail)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns (mixed mixed_columns subst_mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
  (diagonal subst_diagonal weighted_diagonal_change weighted_first_change weighted_product_tail)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialMatrix (product subst_product)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero ratio value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder
  (atLeast_congr_bound atLeast_mono atLeast_zero_of_integral)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (compressedTable subst_compressedTable weighted_compressed_tail)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (fits weighted weighted_iff_floor)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.DiagonalSplitAndCorrectionBudgets
  (zle_neg_of_zero_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: `compressedDiag`, `diagCorrMixed`, and graph-basis certificates
-- ============================================================================

/-- Horner-compress `A` to degree `d`, scale only its first `t` columns by `Y`,
and Horner-compress the product back to degree `d`. -/
def compressedDiag (F m A Y h t k e d : PTm n) : PTm n :=
  let A₀ := compressedTable F m A h k e d
  compressedTable F m (product A₀ (diagonal Y d t k) d h k k) h k (d + d) d

ipra_subst compressedDiag [subst_compressedTable, subst_product, subst_diagonal]

/-- Apply partial-prefix diagonal correction `compressedDiag`, mixed right change `B`,
auxiliary tail `X`, and Horner compression to `d_out`. -/
def diagCorrMixed (F m A Y B X h t r k e d d_out : PTm n) : PTm n :=
  compressedTable F m (mixed (compressedDiag F m A Y h t k e d) B X h r k d) h k (d + d) d_out

ipra_subst diagCorrMixed [subst_compressedTable, subst_mixed, subst_compressedDiag]

/-- 16-conjunct pointwise test for diagonal-corrected mixed tables with explicit `B_P, B_Q`. -/
def diagCorrTest (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  integralRect p B_P r r ⋏
  fitsTail p (changeTable P B_P h r r e) h zero r e u ⋏
  zle (ZT.ofNat zero) v_P ⋏
  fits p Y_P (succ d) v_P ⋏
  fitsTail p P h zero t_P e (u - v_P) ⋏
  integralRect p B_Q r r ⋏
  fitsTail p (changeTable Q B_Q h r r e) h zero r e u ⋏
  zle (ZT.ofNat zero) v_Q ⋏
  fits p Y_Q (succ d) v_Q ⋏
  fitsTail p Q h zero t_Q e (u - v_Q) ⋏
  fitsTail p P h r k e w_P ⋏
  fits p X_P (succ d) (-w_P) ⋏
  fitsTail p Q h r k e w_Q ⋏
  fits p X_Q (succ d) (-w_Q) ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

def diagCorrProbe (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n) : Fm PTm n :=
  gramException p F m
    (diagCorrMixed F m P Y_P B_P X_P h t_P r k e d d_out)
    (diagCorrMixed F m Q Y_Q B_Q X_Q h t_Q r k e d d_out)
    h k d_out g ⟶
    diagCorrTest p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d S_sc u v_P v_Q w_P w_Q g

def diagCorrNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n)
    (u v_P v_Q w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ diagCorrProbe p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc
    u v_P v_Q w_P w_Q (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ diagCorrProbe p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc
    u v_P v_Q w_P w_Q (ZT.ofNat zero))

/-- Partial-prefix diagonal-corrected, mixed right-changed, Horner-compressed Gram certificate. -/
def diagCorrGramChecks (a E_I : ZB) (c : PTm 1) (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (diagCorrMixed (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift t_P) (Syn.shift r)
        (Syn.shift k) (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (diagCorrMixed (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift t_Q) (Syn.shift r)
        (Syn.shift k) (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    diagCorrNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift Y_P) (Syn.shift Y_Q)
      (Syn.shift B_P) (Syn.shift B_Q) (Syn.shift X_P) (Syn.shift X_Q)
      (Syn.shift h) (Syn.shift t_P) (Syn.shift t_Q) (Syn.shift k) (Syn.shift e)
      (Syn.shift d) (Syn.shift d_out) (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (v_P.subst ![var 0, Syn.shift x])
      (v_Q.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

/-- 14-conjunct graph-basis pointwise test (omits both `integralRect` checks). -/
def graphDiagCorrTest (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p (changeTable P (S W_P L_P r) h r r e) h zero r e u ⋏
  zle (ZT.ofNat zero) v_P ⋏
  fits p Y_P (succ d) v_P ⋏
  fitsTail p P h zero t_P e (u - v_P) ⋏
  fitsTail p (changeTable Q (S W_Q L_Q r) h r r e) h zero r e u ⋏
  zle (ZT.ofNat zero) v_Q ⋏
  fits p Y_Q (succ d) v_Q ⋏
  fitsTail p Q h zero t_Q e (u - v_Q) ⋏
  fitsTail p P h r k e w_P ⋏
  fits p X_P (succ d) (-w_P) ⋏
  fitsTail p Q h r k e w_Q ⋏
  fits p X_Q (succ d) (-w_Q) ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

def graphDiagCorrProbe
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n) : Fm PTm n :=
  gramException p F m
    (diagCorrMixed F m P Y_P (S W_P L_P r) X_P h t_P r k e d d_out)
    (diagCorrMixed F m Q Y_Q (S W_Q L_Q r) X_Q h t_Q r k e d d_out)
    h k d_out g ⟶
    graphDiagCorrTest p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d S_sc
      u v_P v_Q w_P w_Q g

def graphDiagCorrNetRow (a E_I : ZB) (c : PTm 1)
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n)
    (u v_P v_Q w_P w_Q : ZT n) : Fm PTm n :=
  (lt p N ⟶ graphDiagCorrProbe p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc
    u v_P v_Q w_P w_Q (gramNetExponent a E_I c p x)) ⋏
  (le N p ⟶ graphDiagCorrProbe p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc
    u v_P v_Q w_P w_Q (ZT.ofNat zero))

/-- Graph-basis diagonal-corrected Gram certificate (zero `integralRect` checks). -/
def graphDiagCorrGramChecks (a E_I : ZB) (c : PTm 1) (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (diagCorrMixed (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r)) (Syn.shift X_P)
        (Syn.shift h) (Syn.shift t_P) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (diagCorrMixed (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r)) (Syn.shift X_Q)
        (Syn.shift h) (Syn.shift t_Q) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    graphDiagCorrNetRow a E_I c (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift Y_P) (Syn.shift Y_Q)
      (Syn.shift W_P) (Syn.shift L_P) (Syn.shift W_Q) (Syn.shift L_Q)
      (Syn.shift X_P) (Syn.shift X_Q) (Syn.shift h) (Syn.shift t_P) (Syn.shift t_Q)
      (Syn.shift k) (Syn.shift e) (Syn.shift d) (Syn.shift d_out)
      (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (v_P.subst ![var 0, Syn.shift x])
      (v_Q.subst ![var 0, Syn.shift x])
      (w_P.subst ![var 0, Syn.shift x])
      (w_Q.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Any nonnegative valuation ratio weights `scalarOne`. -/
theorem weighted_ratio_scalarOne (p : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] weighted p (ratio p v.pos v.neg) scalarOne := by
  have vr := value_ratio p v.pos v.neg hp
  have fl0 : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.Analysis.RationalPrimeSumFloor.atLeast
      p (ZT.ofNat zero) scalarOne :=
    atLeast_zero_of_integral hp (integer p (ZT.ofNat one) hp)
  have fl1 := atLeast_mono (zle_neg_of_zero_le v hv) fl0
  have eq_neg : Γ ⊢[PRAAx] ZT.eq (-(value p (ratio p v.pos v.neg))) (-v) := by
    apply ZT.derive
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_eq vr.andE₂]
  exact (weighted_iff_floor scalarOne hp vr.andE₁).iffMpr (atLeast_congr_bound eq_neg fl1)

private theorem weighted_compressed_prefix_tail (p b F m A h t k e d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (htk : Γ ⊢[PRAAx] le t k)
    (ha : Γ ⊢[PRAAx] weightedTail p b A h zero t e) :
    Γ ⊢[PRAAx] weightedTail p b (compressedTable F m A h k e d) h zero t d := by
  unfold weightedTail _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.weightedRow
  ipra_enter [hi, hj, hlow] with [hp, hm, hf, htk, ha]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_coefficients,
      _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.subst_weightedTail,
      subst_compressedTable,
      _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms.subst_cell,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients]
  ipra_rw [_root_.LeanProofs.IPRA.Analysis.RationalScalarRows.compressed_at
      _ _ _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj htk)]
    using [_root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients]
  exact _root_.LeanProofs.IPRA.Analysis.RationalScalarRows.weighted_compress _ hp hm hf
    (_root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.weighted_at ha hi hj hlow)

/-- 2. Partial-prefix diagonal correction on the first `t` columns preserves `u` on `changeTable`. -/
theorem diag_changed_short_of_fits (p F m A Y B h t r k e d : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (ht : Γ ⊢[PRAAx] le t r) (hrk : Γ ⊢[PRAAx] le r k)
    (hb : Γ ⊢[PRAAx] integralRect p B r r)
    (hshort : Γ ⊢[PRAAx] fitsTail p (changeTable A B h r r e) h zero r e u)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v)
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v)
    (hcols : Γ ⊢[PRAAx] fitsTail p A h zero t e (u - v)) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable (compressedDiag F m A Y h t k e d) B h r r d) h zero r d := by
  have src0 := weighted_compressed_change d hp hm hmd hf hrk
    (fitsTail_to_weightedTail p (changeTable A B h r r e) h zero r e u hp hshort)
  have cols0 := weighted_compressed_prefix_tail p _ F m A h t k e d hp hm hf (le_trans ht hrk)
    (fitsTail_to_weightedTail_divide p A h zero t e u v hp hcols)
  have chg := weighted_diagonal_change hp ht hrk hb src0
    (value_ratio p v.pos v.neg hp).andE₁
    (weighted_ratio_scalarOne p v hp hv)
    (fits_to_weighted_ratio p Y (succ d) v hp hY)
    cols0
  exact weighted_compressed_change d hp hm hmd hf hrk chg

/-- 3. Single-first-column specialization (`t = one`) exercising `weighted_first_change`. -/
theorem first_changed_short_of_fits (p F m A Y B h r k e d : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (h1 : Γ ⊢[PRAAx] le one r) (hrk : Γ ⊢[PRAAx] le r k)
    (hb : Γ ⊢[PRAAx] integralRect p B r r)
    (hshort : Γ ⊢[PRAAx] fitsTail p (changeTable A B h r r e) h zero r e u)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v)
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v)
    (hfirst : Γ ⊢[PRAAx] fitsTail p A h zero one e (u - v)) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable (compressedDiag F m A Y h one k e d) B h r r d) h zero r d := by
  have src0 := weighted_compressed_change d hp hm hmd hf hrk
    (fitsTail_to_weightedTail p (changeTable A B h r r e) h zero r e u hp hshort)
  have cols0 := weighted_compressed_prefix_tail p _ F m A h one k e d hp hm hf (le_trans h1 hrk)
    (fitsTail_to_weightedTail_divide p A h zero one e u v hp hfirst)
  have chg := weighted_first_change hp h1 hrk hb src0
    (value_ratio p v.pos v.neg hp).andE₁
    (weighted_ratio_scalarOne p v hp hv)
    (fits_to_weighted_ratio p Y (succ d) v hp hY)
    cols0
  exact weighted_compressed_change d hp hm hmd hf hrk chg

/-- 4. Auxiliary polynomial clearance survives `compressedDiag` whenever `t ≤ r`. -/
theorem diag_auxiliary_of_fitsTail (p F m A Y X h t r k e d : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (ht : Γ ⊢[PRAAx] le t r)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] auxiliary p (compressedDiag F m A Y h t k e d) X h r k d :=
  auxiliary_of_weights hp
    (multiply_reciprocal_right (ratio p w.pos w.neg) (value_ratio p w.pos w.neg hp).andE₁)
    (weighted_compressed_tail d hp hm hf
      (weighted_product_tail Y hp ht
        (weighted_compressed_tail d hp hm hf
          (fitsTail_to_weightedTail p A h r k e w hp htail))))
    (fits_neg_to_weighted_reciprocal p X (succ d) w hp hX)

/-- 5. Weighted Gram columns for `diagCorrMixed F m A Y B X h t r k e d d_out`. -/
theorem diagCorrMixed_columns (p F m A Y B X h t r k e d d_out : PTm n) (u v w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (ht : Γ ⊢[PRAAx] le t r) (hrk : Γ ⊢[PRAAx] le r k)
    (hb : Γ ⊢[PRAAx] integralRect p B r r)
    (hshort : Γ ⊢[PRAAx] fitsTail p (changeTable A B h r r e) h zero r e u)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v)
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v)
    (hcols : Γ ⊢[PRAAx] fitsTail p A h zero t e (u - v))
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (diagCorrMixed F m A Y B X h t r k e d d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (diag_changed_short_of_fits p F m A Y B h t r k e d u v
        hp hm hmd hf ht hrk hb hshort hv hY hcols)
      (diag_auxiliary_of_fitsTail p F m A Y X h t r k e d w
        hp hm hf ht htail hX))

/-- 6. Graph-basis `diagCorrMixed` columns discharging `integralRect` automatically. -/
theorem graph_diagCorrMixed_columns (p F m A Y W L X h t r k e d d_out : PTm n) (u v w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (ht : Γ ⊢[PRAAx] le t r) (hrk : Γ ⊢[PRAAx] le r k)
    (hshort : Γ ⊢[PRAAx] fitsTail p (changeTable A (S W L r) h r r e) h zero r e u)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v)
    (hY : Γ ⊢[PRAAx] fits p Y (succ d) v)
    (hcols : Γ ⊢[PRAAx] fitsTail p A h zero t e (u - v))
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e w)
    (hX : Γ ⊢[PRAAx] fits p X (succ d) (-w)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (diagCorrMixed F m A Y (S W L r) X h t r k e d d_out) h k d_out :=
  diagCorrMixed_columns p F m A Y (S W L r) X h t r k e d d_out u v w
    hp hm hmd hf ht hrk (integral_of_integer hp (spec W L r).andE₁)
    hshort hv hY hcols htail hX

/-- 7. Convert `diagCorrTest` into `RationalWeightedGramPrice.test` on `diagCorrMixed`. -/
theorem diagCorrTest_to_weightedGramPrice
    (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] diagCorrTest p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d S_sc
      u v_P v_Q w_P w_Q g) :
    Γ ⊢[PRAAx] test p r F m
      (diagCorrMixed F m P Y_P B_P X_P h t_P r k e d d_out)
      (diagCorrMixed F m Q Y_Q B_Q X_Q h t_Q r k e d d_out)
      h k d_out S_sc u g := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hBP := r1.andE₁
  have r2 := r1.andE₂
  have hPs := r2.andE₁
  have r3 := r2.andE₂
  have hvP := r3.andE₁
  have r4 := r3.andE₂
  have hYP := r4.andE₁
  have r5 := r4.andE₂
  have hPc := r5.andE₁
  have r6 := r5.andE₂
  have hBQ := r6.andE₁
  have r7 := r6.andE₂
  have hQs := r7.andE₁
  have r8 := r7.andE₂
  have hvQ := r8.andE₁
  have r9 := r8.andE₂
  have hYQ := r9.andE₁
  have r10 := r9.andE₂
  have hQc := r10.andE₁
  have r11 := r10.andE₂
  have hPt := r11.andE₁
  have r12 := r11.andE₂
  have hXP := r12.andE₁
  have r13 := r12.andE₂
  have hQt := r13.andE₁
  have r14 := r13.andE₂
  have hXQ := r14.andE₁
  have hsh := r14.andE₂
  exact .andI (.andI hF (.andI
    (diagCorrMixed_columns p F m P Y_P B_P X_P h t_P r k e d d_out u v_P w_P
      hp hm hmd hF htP hrk hBP hPs hvP hYP hPc hPt hXP)
    (diagCorrMixed_columns p F m Q Y_Q B_Q X_Q h t_Q r k e d d_out u v_Q w_Q
      hp hm hmd hF htQ hrk hBQ hQs hvQ hYQ hQc hQt hXQ))) hsh

/-- 8. Convert `diagCorrProbe` into `columnShiftProbe` on `diagCorrMixed`. -/
theorem diagCorrProbe_to_columnShift
    (p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] diagCorrProbe p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc
      u v_P v_Q w_P w_Q g) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (diagCorrMixed F m P Y_P B_P X_P h t_P r k e d d_out)
      (diagCorrMixed F m Q Y_Q B_Q X_Q h t_Q r k e d d_out)
      h k d_out S_sc u g :=
  .impI (diagCorrTest_to_weightedGramPrice p r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc
    u v_P v_Q w_P w_Q g hp.wk hm.wk hmd.wk htP.wk htQ.wk hrk.wk (src.wk.impE Prf.hyp0))

/-- 9. Convert `diagCorrGramChecks` into `columnShiftGramChecks` on `diagCorrMixed`. -/
theorem diagCorrGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] diagCorrGramChecks a E_I c u_D v_P v_Q w_P w_Q
      r F m P Q Y_P Y_Q B_P B_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m
      (diagCorrMixed F m P Y_P B_P X_P h t_P r k e d d_out)
      (diagCorrMixed F m Q Y_Q B_Q X_Q h t_Q r k e d d_out)
      h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  rw [show Syn.shift (diagCorrMixed F m P Y_P B_P X_P h t_P r k e d d_out) =
      diagCorrMixed (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (Syn.shift B_P) (Syn.shift X_P) (Syn.shift h) (Syn.shift t_P) (Syn.shift r)
        (Syn.shift k) (Syn.shift e) (Syn.shift d) (Syn.shift d_out) from
      subst_diagCorrMixed (fun i => var i.succ) _ _ _ _ _ _ _ _ _ _ _ _ _,
    show Syn.shift (diagCorrMixed F m Q Y_Q B_Q X_Q h t_Q r k e d d_out) =
      diagCorrMixed (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (Syn.shift B_Q) (Syn.shift X_Q) (Syn.shift h) (Syn.shift t_Q) (Syn.shift r)
        (Syn.shift k) (Syn.shift e) (Syn.shift d) (Syn.shift d_out) from
      subst_diagCorrMixed (fun i => var i.succ) _ _ _ _ _ _ _ _ _ _ _ _ _]
  ipra_enter [hlt, hp] with [hm, hmd, htP, htQ, hrk]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (diagCorrProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hmd.wk htP.wk htQ.wk hrk.wk (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (diagCorrProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hmd.wk htP.wk htQ.wk hrk.wk (row.andE₂.wk.impE Prf.hyp0)))

private theorem graphDiagCorrTest_to_diagCorrTest
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] graphDiagCorrTest p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q
      h t_P t_Q k e d S_sc u v_P v_Q w_P w_Q g) :
    Γ ⊢[PRAAx] diagCorrTest p r F m P Q Y_P Y_Q (S W_P L_P r) (S W_Q L_Q r)
      X_P X_Q h t_P t_Q k e d S_sc u v_P v_Q w_P w_Q g := by
  have hBP := integral_of_integer hp (spec W_P L_P r).andE₁
  have hBQ := integral_of_integer hp (spec W_Q L_Q r).andE₁
  have hF := src.andE₁
  have r1 := src.andE₂
  have hPs := r1.andE₁
  have r2 := r1.andE₂
  have hvP := r2.andE₁
  have r3 := r2.andE₂
  have hYP := r3.andE₁
  have r4 := r3.andE₂
  have hPc := r4.andE₁
  have r5 := r4.andE₂
  have hQs := r5.andE₁
  have r6 := r5.andE₂
  have hvQ := r6.andE₁
  have r7 := r6.andE₂
  have hYQ := r7.andE₁
  have r8 := r7.andE₂
  have hQc := r8.andE₁
  have tail := r8.andE₂
  exact .andI hF (.andI hBP (.andI hPs (.andI hvP (.andI hYP (.andI hPc
    (.andI hBQ (.andI hQs (.andI hvQ (.andI hYQ (.andI hQc tail))))))))))

private theorem graphDiagCorrProbe_to_diagCorrProbe
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q w_P w_Q g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] graphDiagCorrProbe p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q
      h t_P t_Q k e d d_out S_sc u v_P v_Q w_P w_Q g) :
    Γ ⊢[PRAAx] diagCorrProbe p r F m P Q Y_P Y_Q (S W_P L_P r) (S W_Q L_Q r)
      X_P X_Q h t_P t_Q k e d d_out S_sc u v_P v_Q w_P w_Q g :=
  .impI (graphDiagCorrTest_to_diagCorrTest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp.wk (src.wk.impE Prf.hyp0))

/-- 10. Convert `graphDiagCorrGramChecks` into `diagCorrGramChecks`, discharging both `integralRect`
obligations via `RationalGraphColumns.spec`. -/
theorem graphDiagCorrGramChecks_to_diagCorr (a E_I : ZB) (c : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n)
    (src : Γ ⊢[PRAAx] graphDiagCorrGramChecks a E_I c u_D v_P v_Q w_P w_Q
      r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x) :
    Γ ⊢[PRAAx] diagCorrGramChecks a E_I c u_D v_P v_Q w_P w_Q
      r F m P Q Y_P Y_Q (S W_P L_P r) (S W_Q L_Q r) X_P X_Q h t_P t_Q k e d d_out S_sc N x := by
  unfold diagCorrGramChecks diagCorrNetRow
  rw [show Syn.shift (S W_P L_P r) = S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r) from
      subst_S (fun i => var i.succ) W_P L_P r,
    show Syn.shift (S W_Q L_Q r) = S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r) from
      subst_S (fun i => var i.succ) W_Q L_Q r]
  ipra_enter [hlt, hp]
  have hrow := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (graphDiagCorrProbe_to_diagCorrProbe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk (hrow.andE₁.wk.impE Prf.hyp0)))
    (.impI (graphDiagCorrProbe_to_diagCorrProbe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk (hrow.andE₂.wk.impE Prf.hyp0)))

/-- 11. Convert `graphDiagCorrGramChecks` directly into `columnShiftGramChecks`. -/
theorem graphDiagCorrGramChecks_to_columnShift (a E_I : ZB) (c : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] graphDiagCorrGramChecks a E_I c u_D v_P v_Q w_P w_Q
      r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c u_D r F m
      (diagCorrMixed F m P Y_P (S W_P L_P r) X_P h t_P r k e d d_out)
      (diagCorrMixed F m Q Y_Q (S W_Q L_Q r) X_Q h t_Q r k e d d_out)
      h k d_out S_sc N x :=
  diagCorrGramChecks_to_columnShift a E_I c u_D v_P v_Q w_P w_Q
    r F m P Q Y_P Y_Q (S W_P L_P r) (S W_Q L_Q r) X_P X_Q h t_P t_Q k e d d_out S_sc N x
    hm hmd htP htQ hrk
    (graphDiagCorrGramChecks_to_diagCorr a E_I c u_D v_P v_Q w_P w_Q
      r F m P Q Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q h t_P t_Q k e d d_out S_sc N x src)

#print axioms weighted_ratio_scalarOne
#print axioms diag_changed_short_of_fits
#print axioms first_changed_short_of_fits
#print axioms diag_auxiliary_of_fitsTail
#print axioms diagCorrMixed_columns
#print axioms graph_diagCorrMixed_columns
#print axioms diagCorrTest_to_weightedGramPrice
#print axioms diagCorrProbe_to_columnShift
#print axioms diagCorrGramChecks_to_columnShift
#print axioms graphDiagCorrGramChecks_to_diagCorr
#print axioms graphDiagCorrGramChecks_to_columnShift

end LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (7 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates
  (diagCorrGramChecks diagCorrGramChecks_to_columnShift diagCorrMixed
   graphDiagCorrGramChecks graphDiagCorrGramChecks_to_diagCorr)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns (S)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.CompressedDegreeBudgets (le_succ_pred_of_one_le)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `(left, right, entryDegree)` with partial-prefix diagonal-corrected mixed tables. -/
def withDiagCorrTables (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out : PTm n) : CorrectedGramData n :=
  { a with
    left := diagCorrMixed a.modulus a.degree a.left Y_P B_P X_P a.rowCount t_P r a.columnCount
      a.entryDegree d_mid d_out
    right := diagCorrMixed a.modulus a.degree a.right Y_Q B_Q X_Q a.rowCount t_Q r a.columnCount
      a.entryDegree d_mid d_out
    entryDegree := d_out }

/-- Graph-basis variant of `withDiagCorrTables` using `S W_P L_P r` and `S W_Q L_Q r`. -/
def withGraphDiagCorrTables (a : CorrectedGramData n)
    (Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_mid d_out : PTm n) : CorrectedGramData n :=
  a.withDiagCorrTables Y_P Y_Q (S W_P L_P r) (S W_Q L_Q r) X_P X_Q t_P t_Q r d_mid d_out

/-- Diagonal-corrected, mixed right-changed, Horner-compressed Gram certificate on `a`. -/
def diagCorrGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (Y_P Y_Q B_P B_Q X_P X_Q : PTm n) (u_D v_P v_Q w_P w_Q : ZT 2)
    (t_P t_Q r d_mid d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates.diagCorrGramChecks
    a_zb E_I c u_D v_P v_Q w_P w_Q r a.modulus a.degree a.left a.right
    Y_P Y_Q B_P B_Q X_P X_Q a.rowCount t_P t_Q a.columnCount a.entryDegree d_mid d_out S_sc N x

/-- Graph-basis diagonal-corrected Gram certificate on `a` (zero `integralRect` checks). -/
def graphDiagCorrGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c : PTm 1)
    (Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q : PTm n) (u_D v_P v_Q w_P w_Q : ZT 2)
    (t_P t_Q r d_mid d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates.graphDiagCorrGramChecks
    a_zb E_I c u_D v_P v_Q w_P w_Q r a.modulus a.degree a.left a.right
    Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q a.rowCount t_P t_Q a.columnCount a.entryDegree d_mid d_out S_sc N x

/-- 12. Joint `nonzero` and `signedBounds` for diagonal-corrected mixed tables. -/
theorem diagCorr_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out S_sc N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hmd : Δ ⊢[PRAAx] le a.degree (succ d_mid))
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).fullRankOf
      (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.diagCorrGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q B_P B_Q X_P X_Q u_D v_P v_Q w_P w_Q t_P t_Q r d_mid d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_Z (var 0) N)
    (diagCorrGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q w_P w_Q
      r a.modulus a.degree a.left a.right Y_P Y_Q B_P B_Q X_P X_Q a.rowCount t_P t_Q a.columnCount
      a.entryDegree d_mid d_out S_sc N (var 0) hm hmd htP htQ hr hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 13. Graph-basis variant discharging both `integralRect` checks automatically. -/
theorem graphDiagCorr_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_mid d_out S_sc N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hmd : Δ ⊢[PRAAx] le a.degree (succ d_mid))
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_mid d_out).fullRankOf
      (a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_mid d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.graphDiagCorrGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q u_D v_P v_Q w_P w_Q t_P t_Q r d_mid d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_mid d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree :=
  a.diagCorr_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb f_G f_Z
    Y_P Y_Q (S W_P L_P r) (S W_Q L_Q r) X_P X_Q t_P t_Q r d_mid d_out S_sc N C
    u_D v_P v_Q w_P w_Q hN hm hmd htP htQ hr hD_rk
    (graphDiagCorrGramChecks_to_diagCorr a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q w_P w_Q
      r a.modulus a.degree a.left a.right Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q
      a.rowCount t_P t_Q a.columnCount a.entryDegree d_mid d_out S_sc N (var 0) hD_chk)
    hG_chk hZ_chk

/-- 14. Graph-basis `predDegree` specialization (zero `integralRect` and zero `hmd`). -/
theorem graphDiagCorr_predDegree_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out).fullRankOf
      (a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.graphDiagCorrGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q u_D v_P v_Q w_P w_Q t_P t_Q r (pred a.degree) d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree :=
  a.graphDiagCorr_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb f_G f_Z
    Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out S_sc N C
    u_D v_P v_Q w_P w_Q hN hm (le_succ_pred_of_one_le a.degree hm) htP htQ hr hD_rk hD_chk hG_chk hZ_chk

/-- 15. Exact-fee `S = one` graph-basis `predDegree` specialization (zero `integralRect`, `hmd`, `hG_chk`, `hZ_chk`). -/
theorem graphDiagCorr_exact_predDegree_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB)
    (Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_out N C : PTm 1)
    (u_D v_P v_Q w_P w_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out).fullRankOf
      (a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.graphDiagCorrGramChecks a_zb (fees I_zb one a.degree) one
      Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q u_D v_P v_Q w_P w_Q t_P t_Q r (pred a.degree) d_out one N (var 0)) :
    let fm := a.withGraphDiagCorrTables Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r (pred a.degree) d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.graphDiagCorr_predDegree_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree))
    Y_P Y_Q W_P L_P W_Q L_Q X_P X_Q t_P t_Q r d_out one N C u_D v_P v_Q w_P w_Q
    hN hm htP htQ hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 16. Nonvanishing of `((withDiagCorrTables ...).withPrescribedScalars ...).q r`. -/
theorem diagCorr_q_nonzero (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q d_mid d_out : PTm n) (f_G f_Z : ZT 2) (x N r : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).fullRankOf
      (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).D) :
    let fm := a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out
    Γ ⊢[PRAAx] nonzero ((fm.withPrescribedScalars f_G f_Z x N).q r) :=
  (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).prescribedScalars_q_nonzero
    f_G f_Z x N r hm hD_rk

/-- 17. All three factor `norms` for diagonal-corrected mixed tables with prescribed scalars. -/
theorem diagCorrPrescribed_norms_of_strict (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q d_mid d_out : PTm n) (f_G f_Z : ZT 2)
    (x N r D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).prescribedScalars_norms_of_strict
    f_G f_Z x N r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 18. Logarithmic bound for diagonal-corrected mixed tables with prescribed scalars. -/
theorem diagCorrPrescribed_log_of_strict (a : CorrectedGramData n)
    (Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q d_mid d_out : PTm n) (f_G f_Z : ZT 2)
    (x N r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).fullRankOf
      (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withDiagCorrTables Y_P Y_Q B_P B_Q X_P X_Q t_P t_Q r d_mid d_out).prescribedScalars_log_of_strict
    f_G f_Z x N r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

#print axioms diagCorr_and_prescribedScalars_settled_at
#print axioms graphDiagCorr_and_prescribedScalars_settled_at
#print axioms graphDiagCorr_predDegree_settled_at
#print axioms graphDiagCorr_exact_predDegree_settled_at
#print axioms diagCorr_q_nonzero
#print axioms diagCorrPrescribed_norms_of_strict
#print axioms diagCorrPrescribed_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
