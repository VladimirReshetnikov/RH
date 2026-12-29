import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.FrameSelectionTableCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedChange
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightComparison
import IPRADerivations.Analysis.Polynomials.Products.RationalConstantReadout
import IPRADerivations.Foundations.ScaledChangeAndSplitAuxBudgets

/-! # Scaled non-integral right-change and split-auxiliary Gram certificates

Zero-`GRH` module at arbitrary arity `n` extending
`FrameSelectionTableCertificates` with scaled non-integral right changes
(`RationalGraphColumns.weighted_change_scaled`, `weighted_change_transpose`),
weighted complementary split-buffer auxiliary polynomials
(`RationalIntegralColumns.auxiliary_split`), weight weakening
(`RationalIntegralColumns.weaken_tail`), and orbit-measurement readout
recovery (`RationalLocalClearing.Readout.changed_support`):
1. Defines `scaledSplitLeft` and `scaledSplitRight`, supporting arbitrary
   non-integral right changes `(B_P, B_Q)` scaled by `(v_P, v_Q)` and a
   non-integral auxiliary polynomial `G` scaled by `g_G`.
2. Converts a 9-conjunct test (`scaledSplitTest` / `scaledSplitGramChecks`)
   directly into `RationalWeightedGram.columns`, `RationalWeightedGramPrice.test`,
   and `columnShiftGramChecks`.
3. Bridges directly into `CorrectedGramData.withScaledSplitTables`,
   `scaledSplit_and_prescribedScalars_settled_at`, and
   `scaledSplit_exactPrescribed_settled_at`.

Structured into two namespaces matching Waves 25–43:
1. `LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates` (12 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (5 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates
  (columns_compressed)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.FrameSelectionTableCertificates
  (weightedTail_mul_of_sum_val)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTail_to_weightedTail fits_to_weighted_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_commutative)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalConstantMatrix
  (buffer constantTable subst_buffer)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision
  (divide reciprocal subst_reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S changeTable weighted_change_scaled weighted_change_transpose)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (auxiliary auxiliary_buffer auxiliary_split weaken_tail weightedTail)
open _root_.LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout (changed_support)
open _root_.LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns
  (mixed mixed_columns subst_mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_at prescribed_nonzero prescribed_outside
   ratio subst_prescribed value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (compressedTable scaledBuffer subst_compressedTable subst_scaledBuffer)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (fits quotient_value reciprocal_value split_reciprocal weightLe_of_value)
open _root_.LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates
  (fitsTail_to_weightedTail_of_val)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.ScaledChangeAndSplitAuxBudgets
  (zt_add_sub_comm_cancel zt_neg_sub_neg_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: `scaledSplitLeft`, `scaledSplitRight`, and 9-conjunct checks
-- ============================================================================

/-- Left table with arbitrary scaled right change `B_P` and constant buffer `buffer c e`. -/
def scaledSplitLeft (F m P B_P c h r k e d_out : PTm n) : PTm n :=
  compressedTable F m (mixed P B_P (buffer c e) h r k e) h k (e + e) d_out

ipra_subst scaledSplitLeft [subst_compressedTable, subst_mixed, subst_buffer, PTm.subst_add]

/-- Right table with arbitrary scaled right change `B_Q` and weighted complementary buffer
`scaledBuffer G m_G (reciprocal c) e`. -/
def scaledSplitRight (F m Q B_Q G m_G c h r k e d_out : PTm n) : PTm n :=
  compressedTable F m
    (mixed Q B_Q (scaledBuffer G m_G (reciprocal c) e) h r k e) h k (e + e) d_out

ipra_subst scaledSplitRight
  [subst_compressedTable, subst_mixed, subst_scaledBuffer, subst_reciprocal, PTm.subst_add]

/-- 9-conjunct pointwise test supporting non-integral `(B_P, B_Q)` and non-integral `G`. -/
def scaledSplitTest (p r F m P Q B_P B_Q G m_G h k e S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p P h zero r e (u - v_P) ⋏
  integralRect p (scaleMat (ratio p v_P.pos v_P.neg) B_P r r) r r ⋏
  fitsTail p Q h zero r e (u - v_Q) ⋏
  integralRect p (scaleMat (ratio p v_Q.pos v_Q.neg) B_Q r r) r r ⋏
  fitsTail p P h r k e z_c ⋏
  fitsTail p Q h r k e (-z_c - g_G) ⋏
  fits p G m_G g_G ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

def scaledSplitProbe (p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n) : Fm PTm n :=
  gramException p F m
    (scaledSplitLeft F m P B_P c_aux h r k e d_out)
    (scaledSplitRight F m Q B_Q G m_G c_aux h r k e d_out)
    h k d_out g ⟶
    scaledSplitTest p r F m P Q B_P B_Q G m_G h k e S_sc u v_P v_Q z_c g_G g

def scaledSplitNetRow (a E_I : ZB) (c_sc : PTm 1)
    (p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc N x : PTm n)
    (u v_P v_Q z_c g_G : ZT n) : Fm PTm n :=
  (lt p N ⟶ scaledSplitProbe p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc
    u v_P v_Q z_c g_G (gramNetExponent a E_I c_sc p x)) ⋏
  (le N p ⟶ scaledSplitProbe p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc
    u v_P v_Q (ZT.ofNat zero) g_G (ZT.ofNat zero))

/-- Scaled non-integral right-change and split-auxiliary Gram certificate. -/
def scaledSplitGramChecks (a E_I : ZB) (c_sc : PTm 1) (u_D v_P v_Q f_aux g_G : ZT 2)
    (r F m P Q B_P B_Q G m_G h k e d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (scaledSplitLeft (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift B_P)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift e) (Syn.shift d_out))
      (scaledSplitRight (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift B_Q)
        (Syn.shift G) (Syn.shift m_G)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift e) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    scaledSplitNetRow a E_I c_sc (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift B_P) (Syn.shift B_Q)
      (Syn.shift G) (Syn.shift m_G)
      (prescribed f_aux (Syn.shift x) (Syn.shift N))
      (Syn.shift h) (Syn.shift k) (Syn.shift e) (Syn.shift d_out) (Syn.shift S_sc)
      (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (v_P.subst ![var 0, Syn.shift x])
      (v_Q.subst ![var 0, Syn.shift x])
      (f_aux.subst ![var 0, Syn.shift x])
      (g_G.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 12 core theorems
-- ============================================================================

/-- 1. Non-integral right change scaled by `ratio p v.pos v.neg` combining with `u - v`. -/
theorem weighted_change_scaled_of_fits (p A B h r e : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] fitsTail p A h zero r e (u - v))
    (hB : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p v.pos v.neg) B r r) r r) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable A B h r r e) h zero r e :=
  weightedTail_mul_of_sum_val p (ratio p v.pos v.neg) (ratio p (u - v).pos (u - v).neg)
    (ratio p u.pos u.neg) _ h zero r e v (u - v) u hp
    (value_ratio p v.pos v.neg hp)
    (value_ratio p (u - v).pos (u - v).neg hp)
    (value_ratio p u.pos u.neg hp)
    (zt_add_sub_comm_cancel u v)
    (weighted_change_scaled hp (fitsTail_to_weightedTail p A h zero r e (u - v) hp hA) hB)

/-- 2. Transposed non-integral right change scaled by `ratio p v.pos v.neg`. -/
theorem weighted_change_transpose_of_fits (p A B h r e : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] fitsTail p A h zero r e (u - v))
    (hB : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p v.pos v.neg) B r r) r r) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable A (transpose B r r) h r r e) h zero r e :=
  weightedTail_mul_of_sum_val p (ratio p v.pos v.neg) (ratio p (u - v).pos (u - v).neg)
    (ratio p u.pos u.neg) _ h zero r e v (u - v) u hp
    (value_ratio p v.pos v.neg hp)
    (value_ratio p (u - v).pos (u - v).neg hp)
    (value_ratio p u.pos u.neg hp)
    (zt_add_sub_comm_cancel u v)
    (weighted_change_transpose hp (fitsTail_to_weightedTail p A h zero r e (u - v) hp hA) hB)

/-- 3. Weighted complementary split buffer `scaledBuffer G m_G (reciprocal c) e` for non-integral `G`. -/
theorem auxiliary_split_of_fits (p c Q G m_G h r k e : PTm n) (z_c g_G : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hQt : Γ ⊢[PRAAx] fitsTail p Q h r k e (-z_c - g_G))
    (hG : Γ ⊢[PRAAx] fits p G m_G g_G) :
    Γ ⊢[PRAAx] auxiliary p Q (scaledBuffer G m_G (reciprocal c) e) h r k e := by
  have g_val := value_ratio p g_G.pos g_G.neg hp
  have q_val := quotient_value hp (reciprocal_value hp hc) g_val
  have hb := fitsTail_to_weightedTail_of_val p
    (divide (reciprocal c) (ratio p g_G.pos g_G.neg)) Q h r k e (-z_c - g_G) hp q_val hQt
  have inv := (multiply_commutative _ _).eqTrans (split_reciprocal c g_val.andE₁)
  exact auxiliary_split hp hc.andE₁ inv hb (fits_to_weighted_ratio p G m_G g_G hp hG)

/-- 4. Weaken `weightedTail` along any valuation inequality `z_a ≤ z_b`. -/
theorem weaken_tail_of_val (p a b A h k l e : PTm n) (z_a z_b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) z_a)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) z_b)
    (hle : Γ ⊢[PRAAx] zle z_a z_b)
    (src : Γ ⊢[PRAAx] weightedTail p a A h k l e) :
    Γ ⊢[PRAAx] weightedTail p b A h k l e :=
  weaken_tail hp (weightLe_of_value hp ha hb hle) src

/-- 5. Weighted Gram columns for `scaledSplitLeft`. -/
theorem scaledSplitLeft_columns (p c F m P B_P h r k e d_out : PTm n) (u v_P z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (hP : Γ ⊢[PRAAx] fitsTail p P h zero r e (u - v_P))
    (hBP : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p v_P.pos v_P.neg) B_P r r) r r)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hPt : Γ ⊢[PRAAx] fitsTail p P h r k e z_c) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (scaledSplitLeft F m P B_P c h r k e d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (weighted_change_scaled_of_fits p P B_P h r e u v_P hp hP hBP)
      (auxiliary_buffer hp hc.andE₁
        (fitsTail_to_weightedTail_of_val p c P h r k e z_c hp hc hPt)))

/-- 6. Weighted Gram columns for `scaledSplitRight`. -/
theorem scaledSplitRight_columns (p c F m Q B_Q G m_G h r k e d_out : PTm n)
    (u v_Q z_c g_G : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (hQ : Γ ⊢[PRAAx] fitsTail p Q h zero r e (u - v_Q))
    (hBQ : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p v_Q.pos v_Q.neg) B_Q r r) r r)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hQt : Γ ⊢[PRAAx] fitsTail p Q h r k e (-z_c - g_G))
    (hG : Γ ⊢[PRAAx] fits p G m_G g_G) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (scaledSplitRight F m Q B_Q G m_G c h r k e d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (weighted_change_scaled_of_fits p Q B_Q h r e u v_Q hp hQ hBQ)
      (auxiliary_split_of_fits p c Q G m_G h r k e z_c g_G hp hc hQt hG))

/-- 7. Transposed right-change variant of `scaledSplitRight_columns`. -/
theorem transposedSplitRight_columns (p c F m Q B_Q G m_G h r k e d_out : PTm n)
    (u v_Q z_c g_G : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (hQ : Γ ⊢[PRAAx] fitsTail p Q h zero r e (u - v_Q))
    (hBQ : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p v_Q.pos v_Q.neg) B_Q r r) r r)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hQt : Γ ⊢[PRAAx] fitsTail p Q h r k e (-z_c - g_G))
    (hG : Γ ⊢[PRAAx] fits p G m_G g_G) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (scaledSplitRight F m Q (transpose B_Q r r) G m_G c h r k e d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (weighted_change_transpose_of_fits p Q B_Q h r e u v_Q hp hQ hBQ)
      (auxiliary_split_of_fits p c Q G m_G h r k e z_c g_G hp hc hQt hG))

/-- 8. Readout-recovery `scaledSplitLeft` columns via `RationalLocalClearing.Readout.changed_support`. -/
theorem readout_splitLeft_columns
    (g_rd : _root_.LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout n)
    (U : PTm 2) (p c F m A R B L X N y r k e d_out : PTm n) (u z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (target : Γ ⊢[PRAAx] g_rd.checks U p R L X N y)
    (inv : Γ ⊢[PRAAx] g_rd.inverseBound p (ratio p u.pos u.neg) X)
    (eq : Γ ⊢[PRAAx] constantTable A B X r e)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hAt : Γ ⊢[PRAAx] fitsTail p A X r k e z_c) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (scaledSplitLeft F m A (S (matMul R B L X r) L r) c X r k e d_out) X k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (changed_support hp target inv eq)
      (auxiliary_buffer hp hc.andE₁
        (fitsTail_to_weightedTail_of_val p c A X r k e z_c hp hc hAt)))

/-- 9. Readout-recovery `scaledSplitRight` columns via `RationalLocalClearing.Readout.changed_support`. -/
theorem readout_splitRight_columns
    (g_rd : _root_.LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout n)
    (U : PTm 2) (p c F m A R B L G m_G X N y r k e d_out : PTm n) (u z_c g_G : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (target : Γ ⊢[PRAAx] g_rd.checks U p R L X N y)
    (inv : Γ ⊢[PRAAx] g_rd.inverseBound p (ratio p u.pos u.neg) X)
    (eq : Γ ⊢[PRAAx] constantTable A B X r e)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hAt : Γ ⊢[PRAAx] fitsTail p A X r k e (-z_c - g_G))
    (hG : Γ ⊢[PRAAx] fits p G m_G g_G) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (scaledSplitRight F m A (S (matMul R B L X r) L r) G m_G c X r k e d_out) X k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (changed_support hp target inv eq)
      (auxiliary_split_of_fits p c A G m_G X r k e z_c g_G hp hc hAt hG))

/-- 10. Convert `scaledSplitTest` into `RationalWeightedGramPrice.test` on `(scaledSplitLeft, scaledSplitRight)`. -/
theorem scaledSplitTest_to_weightedGramPrice
    (p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (hc : Γ ⊢[PRAAx] nonzero c_aux ⋏ ZT.eq (value p c_aux) z_c)
    (src : Γ ⊢[PRAAx] scaledSplitTest p r F m P Q B_P B_Q G m_G h k e S_sc u v_P v_Q z_c g_G g) :
    Γ ⊢[PRAAx] test p r F m
      (scaledSplitLeft F m P B_P c_aux h r k e d_out)
      (scaledSplitRight F m Q B_Q G m_G c_aux h r k e d_out)
      h k d_out S_sc u g := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hP := r1.andE₁
  have r2 := r1.andE₂
  have hBP := r2.andE₁
  have r3 := r2.andE₂
  have hQ := r3.andE₁
  have r4 := r3.andE₂
  have hBQ := r4.andE₁
  have r5 := r4.andE₂
  have hPt := r5.andE₁
  have r6 := r5.andE₂
  have hQt := r6.andE₁
  have r7 := r6.andE₂
  have hG := r7.andE₁
  have hsh := r7.andE₂
  exact .andI (.andI hF (.andI
    (scaledSplitLeft_columns p c_aux F m P B_P h r k e d_out u v_P z_c
      hp hm hF hrk hP hBP hc hPt)
    (scaledSplitRight_columns p c_aux F m Q B_Q G m_G h r k e d_out u v_Q z_c g_G
      hp hm hF hrk hQ hBQ hc hQt hG))) hsh

/-- 11. Convert `scaledSplitProbe` into `columnShiftProbe` on `(scaledSplitLeft, scaledSplitRight)`. -/
theorem scaledSplitProbe_to_columnShift
    (p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (hc : Γ ⊢[PRAAx] nonzero c_aux ⋏ ZT.eq (value p c_aux) z_c)
    (src : Γ ⊢[PRAAx] scaledSplitProbe p r F m P Q B_P B_Q G m_G c_aux h k e d_out S_sc
      u v_P v_Q z_c g_G g) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (scaledSplitLeft F m P B_P c_aux h r k e d_out)
      (scaledSplitRight F m Q B_Q G m_G c_aux h r k e d_out)
      h k d_out S_sc u g :=
  .impI (scaledSplitTest_to_weightedGramPrice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp.wk hm.wk hrk.wk hc.wk (src.wk.impE Prf.hyp0))

/-- 12. Convert `scaledSplitGramChecks` into `columnShiftGramChecks` on `(scaledSplitLeft, scaledSplitRight)`. -/
theorem scaledSplitGramChecks_to_columnShift (a E_I : ZB) (c_sc : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (r F m P Q B_P B_Q G m_G h k e d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] scaledSplitGramChecks a E_I c_sc u_D v_P v_Q f_aux g_G
      r F m P Q B_P B_Q G m_G h k e d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c_sc u_D r F m
      (scaledSplitLeft F m P B_P (prescribed f_aux x N) h r k e d_out)
      (scaledSplitRight F m Q B_Q G m_G (prescribed f_aux x N) h r k e d_out)
      h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  rw [show Syn.shift (scaledSplitLeft F m P B_P (prescribed f_aux x N) h r k e d_out) =
      scaledSplitLeft (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift B_P)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift e) (Syn.shift d_out) by
      simp only [Syn.shift, subst_scaledSplitLeft, subst_prescribed],
    show Syn.shift (scaledSplitRight F m Q B_Q G m_G (prescribed f_aux x N) h r k e d_out) =
      scaledSplitRight (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift B_Q)
        (Syn.shift G) (Syn.shift m_G)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift e) (Syn.shift d_out) by
      simp only [Syn.shift, subst_scaledSplitRight, subst_prescribed]]
  ipra_enter [hlt, hp] with [hm, hrk]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (scaledSplitProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hrk.wk
      (.andI (prescribed_nonzero f_aux _ _) (prescribed_at f_aux (Syn.shift x) (Syn.shift N) hp.wk Prf.hyp0))
      (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (scaledSplitProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hrk.wk
      (.andI (prescribed_nonzero f_aux _ _) (prescribed_outside f_aux (Syn.shift x) (Syn.shift N) hp.wk Prf.hyp0))
      (row.andE₂.wk.impE Prf.hyp0)))

#print axioms weighted_change_scaled_of_fits
#print axioms weighted_change_transpose_of_fits
#print axioms auxiliary_split_of_fits
#print axioms weaken_tail_of_val
#print axioms scaledSplitLeft_columns
#print axioms scaledSplitRight_columns
#print axioms transposedSplitRight_columns
#print axioms readout_splitLeft_columns
#print axioms readout_splitRight_columns
#print axioms scaledSplitTest_to_weightedGramPrice
#print axioms scaledSplitProbe_to_columnShift
#print axioms scaledSplitGramChecks_to_columnShift

end LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (5 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_nonzero)
open _root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates
  (scaledSplitGramChecks scaledSplitGramChecks_to_columnShift scaledSplitLeft scaledSplitRight)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `(left, right, entryDegree)` with scaled non-integral right-change split-buffer tables. -/
def withScaledSplitTables (a : CorrectedGramData n)
    (B_P B_Q G m_G : PTm n) (f_aux : ZT 2) (x N r d_out : PTm n) : CorrectedGramData n :=
  { a with
    left := scaledSplitLeft a.modulus a.degree a.left B_P
      (prescribed f_aux x N) a.rowCount r a.columnCount a.entryDegree d_out
    right := scaledSplitRight a.modulus a.degree a.right B_Q G m_G
      (prescribed f_aux x N) a.rowCount r a.columnCount a.entryDegree d_out
    entryDegree := d_out }

/-- Scaled non-integral right-change split-buffer Gram certificate on `a`. -/
def scaledSplitGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c_sc : PTm 1)
    (B_P B_Q G m_G : PTm n) (u_D v_P v_Q f_aux g_G : ZT 2)
    (r d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates.scaledSplitGramChecks
    a_zb E_I c_sc u_D v_P v_Q f_aux g_G r a.modulus a.degree a.left a.right
    B_P B_Q G m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N x

/-- 13. Joint `nonzero` and `signedBounds` for scaled non-integral split-buffer tables. -/
theorem scaledSplit_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z f_aux g_G : ZT 2)
    (B_P B_Q G m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) S_sc
      B_P B_Q G m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (prescribed f_G (var 0) N) (prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (prescribed_nonzero f_G (var 0) N) (prescribed_nonzero f_Z (var 0) N)
    (scaledSplitGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_aux g_G
      r a.modulus a.degree a.left a.right B_P B_Q G m_G
      a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
      hm hr hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 14. Exact-fee `S = one` specialization (no `hG_chk`, `hZ_chk`, `d_mid`, or `hmd`). -/
theorem scaledSplit_exactPrescribed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_aux g_G : ZT 2)
    (B_P B_Q G m_G r d_out N C : PTm 1)
    (u_D v_P v_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.scaledSplitGramChecks a_zb (fees I_zb one a.degree) one
      B_P B_Q G m_G u_D v_P v_Q f_aux g_G r d_out one N (var 0)) :
    let fm := a.withScaledSplitTables B_P B_Q G m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.scaledSplit_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree)) f_aux g_G
    B_P B_Q G m_G r d_out one N C u_D v_P v_Q
    hN hm hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 15. Nonvanishing of `((withScaledSplitTables ...).withPrescribedScalars ...).q r`. -/
theorem scaledSplit_q_nonzero (a : CorrectedGramData n)
    (B_P B_Q G m_G : PTm n) (f_aux f_G f_Z : ZT 2) (x N r d_out : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).D) :
    let fm := a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out
    Γ ⊢[PRAAx] nonzero ((fm.withPrescribedScalars f_G f_Z x N).q r) :=
  (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).prescribedScalars_q_nonzero
    f_G f_Z x N r hm hD_rk

/-- 16. All three factor `norms` for scaled non-integral split-buffer tables. -/
theorem scaledSplitPrescribed_norms_of_strict (a : CorrectedGramData n)
    (B_P B_Q G m_G : PTm n) (f_aux f_G f_Z : ZT 2)
    (x N r d_out D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).prescribedScalars_norms_of_strict
    f_G f_Z x N r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 17. Logarithmic bound for scaled non-integral split-buffer tables. -/
theorem scaledSplitPrescribed_log_of_strict (a : CorrectedGramData n)
    (B_P B_Q G m_G : PTm n) (f_aux f_G f_Z : ZT 2)
    (x N r d_out P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G m_G f_aux x N r d_out).prescribedScalars_log_of_strict
    f_G f_Z x N r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

#print axioms scaledSplit_and_prescribedScalars_settled_at
#print axioms scaledSplit_exactPrescribed_settled_at
#print axioms scaledSplit_q_nonzero
#print axioms scaledSplitPrescribed_norms_of_strict
#print axioms scaledSplitPrescribed_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
