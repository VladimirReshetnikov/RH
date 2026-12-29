import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SplitBufferAuxiliaryCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalSelectionWeights
import IPRADerivations.Foundations.FrameSelectionWeightBudgets

/-! # Frame-selection and complementary split-buffer Gram certificates

Zero-`GRH` module at arbitrary arity `n` extending
`SplitBufferAuxiliaryCertificates` with prescribed-prefix frame selection
(`RationalPolynomialMatrix.selection`, `selection_left`, `selection_right`,
`product_response`, `transpose_response`):
1. Defines `selLeft`, `selRight`, `frameSelLeft`, and `frameSelRight`,
   eliminating intermediate degree `d_mid`, separate basis changes `(B_P, B_Q)`,
   separate auxiliary polynomials `(X_P, X_Q)`, and separate auxiliary weights
   `(w_P, w_Q)` in favor of a single prescribed scalar `c_aux := prescribed f_aux x N`.
2. Converts a 10-conjunct frame-selection test (`frameSelTest` /
   `frameSelGramChecks`) directly into `RationalWeightedGram.columns`,
   `RationalWeightedGramPrice.test`, and `columnShiftGramChecks`.
3. Bridges directly into `CorrectedGramData.withFrameSelTables`,
   `frameSel_and_prescribedScalars_settled_at`, and
   `frameSel_exactPrescribed_settled_at`.

Structured into two namespaces matching Waves 25–42:
1. `LeanProofs.IPRA.Analysis.FrameSelectionTableCertificates` (12 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (5 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.FrameSelectionTableCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates
  (columns_compressed)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence
  (subst_transpose transpose)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTail_to_weightedTail)
open _root_.LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates (measured_graph_short)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalConstantMatrix (buffer subst_buffer)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (reciprocal subst_reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalFullRankSolver (fullColumns leftInverse)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S changeTable onFrame onFrame_of_response response_of_values subst_S)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (auxiliary_buffer auxiliary_reciprocal subst_weightedTail weightedTail weighted_at)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (integralRect matEq matMul subst_matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns
  (mixed mixed_columns subst_mixed)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialMatrix
  (product product_response selection selection_left selection_right
   selection_transpose selection_values subst_product subst_selection transpose_response)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_at prescribed_nonzero prescribed_outside
   ratio subst_nonzero subst_prescribed subst_value value value_multiply value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (compressedTable scaledBuffer subst_compressedTable subst_scaledBuffer)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent reciprocal_value)
open _root_.LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates
  (fitsTail_to_weightedTail_of_val)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.FrameSelectionWeightBudgets
  (zt_add_neg_sub_cancel zt_add_sub_left_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: `selLeft`, `selRight`, `frameSelLeft`, `frameSelRight`
-- ============================================================================

/-- Right-oriented product of frame table `T` with selection table `selection D B₀ Y k m_fr r e`. -/
def selRight (T D B₀ Y h k m_fr r e : PTm n) : PTm n :=
  product T (selection D B₀ Y k m_fr r e) e h k k

ipra_subst selRight [subst_product, subst_selection]

/-- Left-oriented (transposed) product of `selection D B₀ Y k m_fr r e` with frame table `T`. -/
def selLeft (T D B₀ Y h k m_fr r e : PTm n) : PTm n :=
  transpose (product (transpose (selection D B₀ Y k m_fr r e) k k)
    (transpose T h k) e k k h) k h

ipra_subst selLeft [subst_transpose, subst_product, subst_selection]

/-- Left table: `selLeft`, graph basis `S (matMul R B₀ L_fr m_fr r) L_fr r`,
constant buffer `buffer c (e + e)`, and Horner compression to `d_out`. -/
def frameSelLeft (F m T D B₀ Y R L_fr c h k m_fr r e d_out : PTm n) : PTm n :=
  compressedTable F m
    (mixed (selLeft T D B₀ Y h k m_fr r e)
      (S (matMul R B₀ L_fr m_fr r) L_fr r)
      (buffer c (e + e)) h r k (e + e))
    h k ((e + e) + (e + e)) d_out

ipra_subst frameSelLeft
  [subst_compressedTable, subst_mixed, subst_selLeft, subst_S, subst_matMul,
   subst_buffer, PTm.subst_add]

/-- Right table: `selRight`, graph basis `S (matMul R B₀ L_fr m_fr r) L_fr r`,
complementary scaled buffer `scaledBuffer G m_G (reciprocal c) (e + e)`,
and Horner compression to `d_out`. -/
def frameSelRight (F m T D B₀ Y R L_fr G m_G c h k m_fr r e d_out : PTm n) : PTm n :=
  compressedTable F m
    (mixed (selRight T D B₀ Y h k m_fr r e)
      (S (matMul R B₀ L_fr m_fr r) L_fr r)
      (scaledBuffer G m_G (reciprocal c) (e + e)) h r k (e + e))
    h k ((e + e) + (e + e)) d_out

ipra_subst frameSelRight
  [subst_compressedTable, subst_mixed, subst_selRight, subst_S, subst_matMul,
   subst_scaledBuffer, subst_reciprocal, PTm.subst_add]

/-- 10-conjunct frame-selection pointwise test (no `d_mid`, `B_P/B_Q`, `X_P/X_Q`, or `w_P/w_Q`). -/
def frameSelTest (p r F m P Q D_P Y_P D_Q Y_Q F_fr H_fr m_fr L_fr G m_G h k e S_sc : PTm n)
    (u u_P u_Q z_c g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  integralRect p H_fr m_fr L_fr ⋏
  fitsTail p P h zero k e u_P ⋏
  onFrame p (ratio p (u - u_P).pos (u - u_P).neg) D_P F_fr k m_fr e ⋏
  fitsTail p Q h zero k e u_Q ⋏
  onFrame p (ratio p (u - u_Q).pos (u - u_Q).neg) D_Q F_fr k m_fr e ⋏
  fitsTail p Y_P k zero (monus k r) e (z_c - u_P) ⋏
  fitsTail p Y_Q k zero (monus k r) e (-z_c - u_Q) ⋏
  coefficients p G m_G ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

def frameSelProbe
    (p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G c_aux h k e d_out S_sc : PTm n)
    (u u_P u_Q z_c g : ZT n) : Fm PTm n :=
  gramException p F m
    (frameSelLeft F m P D_P B₀_P Y_P R_fr L_fr c_aux h k m_fr r e d_out)
    (frameSelRight F m Q D_Q B₀_Q Y_Q R_fr L_fr G m_G c_aux h k m_fr r e d_out)
    h k d_out g ⟶
    frameSelTest p r F m P Q D_P Y_P D_Q Y_Q F_fr H_fr m_fr L_fr G m_G h k e S_sc
      u u_P u_Q z_c g

def frameSelNetRow (a E_I : ZB) (c_sc : PTm 1)
    (p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G c_aux h k e d_out S_sc N x : PTm n)
    (u u_P u_Q z_c : ZT n) : Fm PTm n :=
  (lt p N ⟶ frameSelProbe p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G
    c_aux h k e d_out S_sc u u_P u_Q z_c (gramNetExponent a E_I c_sc p x)) ⋏
  (le N p ⟶ frameSelProbe p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G
    c_aux h k e d_out S_sc u u_P u_Q (ZT.ofNat zero) (ZT.ofNat zero))

/-- Frame-selection Gram certificate using `c_aux := prescribed f_aux x N`. -/
def frameSelGramChecks (a E_I : ZB) (c_sc : PTm 1) (u_D u_P u_Q f_aux : ZT 2)
    (r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G h k e d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (frameSelLeft (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift D_P)
        (Syn.shift B₀_P) (Syn.shift Y_P) (Syn.shift R_fr) (Syn.shift L_fr)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift k) (Syn.shift m_fr) (Syn.shift r) (Syn.shift e) (Syn.shift d_out))
      (frameSelRight (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift D_Q)
        (Syn.shift B₀_Q) (Syn.shift Y_Q) (Syn.shift R_fr) (Syn.shift L_fr)
        (Syn.shift G) (Syn.shift m_G)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift k) (Syn.shift m_fr) (Syn.shift r) (Syn.shift e) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    frameSelNetRow a E_I c_sc (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift D_P) (Syn.shift B₀_P) (Syn.shift Y_P)
      (Syn.shift D_Q) (Syn.shift B₀_Q) (Syn.shift Y_Q)
      (Syn.shift F_fr) (Syn.shift H_fr) (Syn.shift R_fr) (Syn.shift m_fr) (Syn.shift L_fr)
      (Syn.shift G) (Syn.shift m_G)
      (prescribed f_aux (Syn.shift x) (Syn.shift N))
      (Syn.shift h) (Syn.shift k) (Syn.shift e) (Syn.shift d_out) (Syn.shift S_sc)
      (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (u_P.subst ![var 0, Syn.shift x])
      (u_Q.subst ![var 0, Syn.shift x])
      (f_aux.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 12 core theorems
-- ============================================================================

/-- 1. Transfer `weightedTail` between two nonzero scalars with equal `p`-adic valuation. -/
theorem weightedTail_of_eq_value (p a b A h k l e : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) z)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) z)
    (src : Γ ⊢[PRAAx] weightedTail p a A h k l e) :
    Γ ⊢[PRAAx] weightedTail p b A h k l e := by
  unfold weightedTail _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.weightedRow
  ipra_enter [hi, hj, hlow] with [hp, ha, hb, src]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      subst_nonzero, subst_value, subst_weightedTail,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients, subst_cell]
  exact (coefficients_iff_exponent _ _ hp hb).iffMpr
    ((coefficients_iff_exponent _ _ hp ha).iffMp (weighted_at src hi hj hlow))

/-- 2. Transfer `weightedTail p (multiply a b)` to `weightedTail p c` when `z_a + z_b = z_c`. -/
theorem weightedTail_mul_of_sum_val (p a b c A h k l e : PTm n) (z_a z_b z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) z_a)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) z_b)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hsum : Γ ⊢[PRAAx] ZT.eq (z_a + z_b) z_c)
    (src : Γ ⊢[PRAAx] weightedTail p (multiply a b) A h k l e) :
    Γ ⊢[PRAAx] weightedTail p c A h k l e := by
  have vm := value_multiply p a b hp ha.andE₁ hb.andE₁
  have veq : Γ ⊢[PRAAx] ZT.eq (value p (multiply a b)) z_c := by
    apply ZT.derive
    rw [ZT.toZ_eq vm.andE₂, ZT.toZ_add, ZT.toZ_eq ha.andE₂, ZT.toZ_eq hb.andE₂,
      ← ZT.toZ_add, ZT.toZ_eq hsum]
  exact weightedTail_of_eq_value p (multiply a b) c A h k l e z_c hp
    (.andI vm.andE₁ veq) hc src

/-- 3. Convert a `fitsTail` bound on `changeTable D (leftInverse F_fr m_fr m_fr)` into `onFrame`. -/
theorem onFrame_of_fitsTail_leftInverse (p D F_fr k m_fr e : PTm n) (u_D : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] fitsTail p (changeTable D (leftInverse F_fr m_fr m_fr) k m_fr m_fr e)
      k zero m_fr e u_D) :
    Γ ⊢[PRAAx] onFrame p (ratio p u_D.pos u_D.neg) D F_fr k m_fr e :=
  onFrame_of_response hp
    (response_of_values _ _ _ _ _ _ _ (.allI (.impI (.allI (.impI (.allI (.eqRefl _)))))))
    (fitsTail_to_weightedTail _ _ _ _ _ _ _ hp src)

/-- 4. Short-column graph-basis bound for `selRight` from `onFrame` and `weightedTail`. -/
theorem selRight_short_of_frame (p T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e : PTm n)
    (u u_T : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H_fr m_fr L_fr)
    (frame : Γ ⊢[PRAAx] fitsTail p T h zero k e u_T)
    (inner : Γ ⊢[PRAAx] onFrame p (ratio p (u - u_T).pos (u - u_T).neg) D F_fr k m_fr e) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable (selRight T D B₀ Y h k m_fr r e)
        (S (matMul R_fr B₀ L_fr m_fr r) L_fr r) h r r (e + e)) h zero r (e + e) := by
  have act := product_response T h hrk (selection_values D B₀ Y k m_fr r e)
  have raw := measured_graph_short p
    (multiply (ratio p u_T.pos u_T.neg) (ratio p (u - u_T).pos (u - u_T).neg))
    (selRight T D B₀ Y h k m_fr r e) (product T D e h k m_fr)
    B₀ F_fr R_fr H_fr h m_fr L_fr r (e + e)
    hp full back hi act
    (_root_.LeanProofs.IPRA.Analysis.RationalGraphColumns.product_onFrame hp
      (fitsTail_to_weightedTail p T h zero k e u_T hp frame) inner)
  exact weightedTail_mul_of_sum_val p
    (ratio p u_T.pos u_T.neg) (ratio p (u - u_T).pos (u - u_T).neg) (ratio p u.pos u.neg)
    _ h zero r (e + e) u_T (u - u_T) u hp
    (value_ratio p u_T.pos u_T.neg hp)
    (value_ratio p (u - u_T).pos (u - u_T).neg hp)
    (value_ratio p u.pos u.neg hp)
    (zt_add_sub_left_cancel u_T u) raw

/-- 5. Short-column graph-basis bound for `selLeft` from `onFrame` and `weightedTail`. -/
theorem selLeft_short_of_frame (p T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e : PTm n)
    (u u_T : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H_fr m_fr L_fr)
    (frame : Γ ⊢[PRAAx] fitsTail p T h zero k e u_T)
    (inner : Γ ⊢[PRAAx] onFrame p (ratio p (u - u_T).pos (u - u_T).neg) D F_fr k m_fr e) :
    Γ ⊢[PRAAx] weightedTail p (ratio p u.pos u.neg)
      (changeTable (selLeft T D B₀ Y h k m_fr r e)
        (S (matMul R_fr B₀ L_fr m_fr r) L_fr r) h r r (e + e)) h zero r (e + e) := by
  have act := transpose_response T h hrk (selection_transpose D B₀ Y m_fr e hrk)
  have raw := measured_graph_short p
    (multiply (ratio p u_T.pos u_T.neg) (ratio p (u - u_T).pos (u - u_T).neg))
    (selLeft T D B₀ Y h k m_fr r e) (product T D e h k m_fr)
    B₀ F_fr R_fr H_fr h m_fr L_fr r (e + e)
    hp full back hi act
    (_root_.LeanProofs.IPRA.Analysis.RationalGraphColumns.product_onFrame hp
      (fitsTail_to_weightedTail p T h zero k e u_T hp frame) inner)
  exact weightedTail_mul_of_sum_val p
    (ratio p u_T.pos u_T.neg) (ratio p (u - u_T).pos (u - u_T).neg) (ratio p u.pos u.neg)
    _ h zero r (e + e) u_T (u - u_T) u hp
    (value_ratio p u_T.pos u_T.neg hp)
    (value_ratio p (u - u_T).pos (u - u_T).neg hp)
    (value_ratio p u.pos u.neg hp)
    (zt_add_sub_left_cancel u_T u) raw

/-- 6. Weighted Gram columns for `frameSelLeft` (`selLeft` + constant auxiliary buffer). -/
theorem selLeft_splitLeft_columns
    (p c F m T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e d_out : PTm n)
    (u u_T z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H_fr m_fr L_fr)
    (frame : Γ ⊢[PRAAx] fitsTail p T h zero k e u_T)
    (inner : Γ ⊢[PRAAx] onFrame p (ratio p (u - u_T).pos (u - u_T).neg) D F_fr k m_fr e)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hY : Γ ⊢[PRAAx] fitsTail p Y k zero (monus k r) e (z_c - u_T)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (frameSelLeft F m T D B₀ Y R_fr L_fr c h k m_fr r e d_out) h k d_out := by
  have tail := weightedTail_mul_of_sum_val p
    (ratio p u_T.pos u_T.neg) (ratio p (z_c - u_T).pos (z_c - u_T).neg) c
    _ h r k (e + e) u_T (z_c - u_T) z_c hp
    (value_ratio p u_T.pos u_T.neg hp)
    (value_ratio p (z_c - u_T).pos (z_c - u_T).neg hp) hc
    (zt_add_sub_left_cancel u_T z_c)
    (selection_left D B₀ m_fr hp
      (fitsTail_to_weightedTail p T h zero k e u_T hp frame)
      (fitsTail_to_weightedTail p Y k zero (monus k r) e (z_c - u_T) hp hY))
  exact columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (selLeft_short_of_frame p T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e u u_T
        hp hrk full back hi frame inner)
      (auxiliary_buffer hp hc.andE₁ tail))

/-- 7. Right-oriented variant: `selRight` + constant auxiliary buffer. -/
theorem selRight_splitLeft_columns
    (p c F m T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e d_out : PTm n)
    (u u_T z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H_fr m_fr L_fr)
    (frame : Γ ⊢[PRAAx] fitsTail p T h zero k e u_T)
    (inner : Γ ⊢[PRAAx] onFrame p (ratio p (u - u_T).pos (u - u_T).neg) D F_fr k m_fr e)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hY : Γ ⊢[PRAAx] fitsTail p Y k zero (monus k r) e (z_c - u_T)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (compressedTable F m
        (mixed (selRight T D B₀ Y h k m_fr r e)
          (S (matMul R_fr B₀ L_fr m_fr r) L_fr r)
          (buffer c (e + e)) h r k (e + e))
        h k ((e + e) + (e + e)) d_out) h k d_out := by
  have tail := weightedTail_mul_of_sum_val p
    (ratio p u_T.pos u_T.neg) (ratio p (z_c - u_T).pos (z_c - u_T).neg) c
    _ h r k (e + e) u_T (z_c - u_T) z_c hp
    (value_ratio p u_T.pos u_T.neg hp)
    (value_ratio p (z_c - u_T).pos (z_c - u_T).neg hp) hc
    (zt_add_sub_left_cancel u_T z_c)
    (selection_right D B₀ m_fr hp
      (fitsTail_to_weightedTail p T h zero k e u_T hp frame)
      (fitsTail_to_weightedTail p Y k zero (monus k r) e (z_c - u_T) hp hY))
  exact columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (selRight_short_of_frame p T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e u u_T
        hp hrk full back hi frame inner)
      (auxiliary_buffer hp hc.andE₁ tail))

/-- 8. Weighted Gram columns for `frameSelRight` (`selRight` + complementary scaled buffer). -/
theorem selRight_splitRight_columns
    (p c F m T D B₀ Y F_fr H_fr R_fr G m_G h k m_fr L_fr r e d_out : PTm n)
    (u u_T z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H_fr m_fr L_fr)
    (frame : Γ ⊢[PRAAx] fitsTail p T h zero k e u_T)
    (inner : Γ ⊢[PRAAx] onFrame p (ratio p (u - u_T).pos (u - u_T).neg) D F_fr k m_fr e)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hG : Γ ⊢[PRAAx] coefficients p G m_G)
    (hY : Γ ⊢[PRAAx] fitsTail p Y k zero (monus k r) e (-z_c - u_T)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (frameSelRight F m T D B₀ Y R_fr L_fr G m_G c h k m_fr r e d_out) h k d_out := by
  have tail := weightedTail_mul_of_sum_val p
    (ratio p u_T.pos u_T.neg) (ratio p (-z_c - u_T).pos (-z_c - u_T).neg) (reciprocal c)
    _ h r k (e + e) u_T (-z_c - u_T) (-z_c) hp
    (value_ratio p u_T.pos u_T.neg hp)
    (value_ratio p (-z_c - u_T).pos (-z_c - u_T).neg hp)
    (reciprocal_value hp hc)
    (zt_add_neg_sub_cancel u_T z_c)
    (selection_right D B₀ m_fr hp
      (fitsTail_to_weightedTail p T h zero k e u_T hp frame)
      (fitsTail_to_weightedTail p Y k zero (monus k r) e (-z_c - u_T) hp hY))
  exact columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (selRight_short_of_frame p T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e u u_T
        hp hrk full back hi frame inner)
      (auxiliary_reciprocal hp hc.andE₁ tail hG))

/-- 9. Left-oriented variant: `selLeft` + complementary scaled buffer. -/
theorem selLeft_splitRight_columns
    (p c F m T D B₀ Y F_fr H_fr R_fr G m_G h k m_fr L_fr r e d_out : PTm n)
    (u u_T z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H_fr m_fr L_fr)
    (frame : Γ ⊢[PRAAx] fitsTail p T h zero k e u_T)
    (inner : Γ ⊢[PRAAx] onFrame p (ratio p (u - u_T).pos (u - u_T).neg) D F_fr k m_fr e)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hG : Γ ⊢[PRAAx] coefficients p G m_G)
    (hY : Γ ⊢[PRAAx] fitsTail p Y k zero (monus k r) e (-z_c - u_T)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (compressedTable F m
        (mixed (selLeft T D B₀ Y h k m_fr r e)
          (S (matMul R_fr B₀ L_fr m_fr r) L_fr r)
          (scaledBuffer G m_G (reciprocal c) (e + e)) h r k (e + e))
        h k ((e + e) + (e + e)) d_out) h k d_out := by
  have tail := weightedTail_mul_of_sum_val p
    (ratio p u_T.pos u_T.neg) (ratio p (-z_c - u_T).pos (-z_c - u_T).neg) (reciprocal c)
    _ h r k (e + e) u_T (-z_c - u_T) (-z_c) hp
    (value_ratio p u_T.pos u_T.neg hp)
    (value_ratio p (-z_c - u_T).pos (-z_c - u_T).neg hp)
    (reciprocal_value hp hc)
    (zt_add_neg_sub_cancel u_T z_c)
    (selection_left D B₀ m_fr hp
      (fitsTail_to_weightedTail p T h zero k e u_T hp frame)
      (fitsTail_to_weightedTail p Y k zero (monus k r) e (-z_c - u_T) hp hY))
  exact columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (selLeft_short_of_frame p T D B₀ Y F_fr H_fr R_fr h k m_fr L_fr r e u u_T
        hp hrk full back hi frame inner)
      (auxiliary_reciprocal hp hc.andE₁ tail hG))

/-- 10. Convert `frameSelTest` into `RationalWeightedGramPrice.test` on `(frameSelLeft, frameSelRight)`. -/
theorem frameSelTest_to_weightedGramPrice
    (p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G c_aux h k e d_out S_sc : PTm n)
    (u u_P u_Q z_c g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hc : Γ ⊢[PRAAx] nonzero c_aux ⋏ ZT.eq (value p c_aux) z_c)
    (src : Γ ⊢[PRAAx] frameSelTest p r F m P Q D_P Y_P D_Q Y_Q F_fr H_fr m_fr L_fr G m_G h k e S_sc
      u u_P u_Q z_c g) :
    Γ ⊢[PRAAx] test p r F m
      (frameSelLeft F m P D_P B₀_P Y_P R_fr L_fr c_aux h k m_fr r e d_out)
      (frameSelRight F m Q D_Q B₀_Q Y_Q R_fr L_fr G m_G c_aux h k m_fr r e d_out)
      h k d_out S_sc u g := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hi := r1.andE₁
  have r2 := r1.andE₂
  have hP := r2.andE₁
  have r3 := r2.andE₂
  have hDP := r3.andE₁
  have r4 := r3.andE₂
  have hQ := r4.andE₁
  have r5 := r4.andE₂
  have hDQ := r5.andE₁
  have r6 := r5.andE₂
  have hYP := r6.andE₁
  have r7 := r6.andE₂
  have hYQ := r7.andE₁
  have r8 := r7.andE₂
  have hG := r8.andE₁
  have hsh := r8.andE₂
  exact .andI (.andI hF (.andI
    (selLeft_splitLeft_columns p c_aux F m P D_P B₀_P Y_P F_fr H_fr R_fr h k m_fr L_fr r e d_out
      u u_P z_c hp hm hF hrk full back hi hP hDP hc hYP)
    (selRight_splitRight_columns p c_aux F m Q D_Q B₀_Q Y_Q F_fr H_fr R_fr G m_G h k m_fr L_fr r e d_out
      u u_Q z_c hp hm hF hrk full back hi hQ hDQ hc hG hYQ))) hsh

/-- 11. Convert `frameSelProbe` into `columnShiftProbe` on `(frameSelLeft, frameSelRight)`. -/
theorem frameSelProbe_to_columnShift
    (p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G c_aux h k e d_out S_sc : PTm n)
    (u u_P u_Q z_c g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hc : Γ ⊢[PRAAx] nonzero c_aux ⋏ ZT.eq (value p c_aux) z_c)
    (src : Γ ⊢[PRAAx] frameSelProbe p r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G
      c_aux h k e d_out S_sc u u_P u_Q z_c g) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (frameSelLeft F m P D_P B₀_P Y_P R_fr L_fr c_aux h k m_fr r e d_out)
      (frameSelRight F m Q D_Q B₀_Q Y_Q R_fr L_fr G m_G c_aux h k m_fr r e d_out)
      h k d_out S_sc u g :=
  .impI (frameSelTest_to_weightedGramPrice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp.wk hm.wk hrk.wk full.wk back.wk hc.wk (src.wk.impE Prf.hyp0))

/-- 12. Convert `frameSelGramChecks` into `columnShiftGramChecks` on `(frameSelLeft, frameSelRight)`. -/
theorem frameSelGramChecks_to_columnShift (a E_I : ZB) (c_sc : PTm 1)
    (u_D u_P u_Q f_aux : ZT 2)
    (r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G h k e d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hrk : Γ ⊢[PRAAx] le r k)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (src : Γ ⊢[PRAAx] frameSelGramChecks a E_I c_sc u_D u_P u_Q f_aux
      r F m P Q D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G h k e d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c_sc u_D r F m
      (frameSelLeft F m P D_P B₀_P Y_P R_fr L_fr (prescribed f_aux x N) h k m_fr r e d_out)
      (frameSelRight F m Q D_Q B₀_Q Y_Q R_fr L_fr G m_G (prescribed f_aux x N) h k m_fr r e d_out)
      h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  rw [show Syn.shift (frameSelLeft F m P D_P B₀_P Y_P R_fr L_fr (prescribed f_aux x N) h k m_fr r e d_out) =
      frameSelLeft (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift D_P)
        (Syn.shift B₀_P) (Syn.shift Y_P) (Syn.shift R_fr) (Syn.shift L_fr)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift k) (Syn.shift m_fr) (Syn.shift r) (Syn.shift e) (Syn.shift d_out) by
      simp only [Syn.shift, subst_frameSelLeft, subst_prescribed],
    show Syn.shift (frameSelRight F m Q D_Q B₀_Q Y_Q R_fr L_fr G m_G (prescribed f_aux x N) h k m_fr r e d_out) =
      frameSelRight (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift D_Q)
        (Syn.shift B₀_Q) (Syn.shift Y_Q) (Syn.shift R_fr) (Syn.shift L_fr)
        (Syn.shift G) (Syn.shift m_G)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift k) (Syn.shift m_fr) (Syn.shift r) (Syn.shift e) (Syn.shift d_out) by
      simp only [Syn.shift, subst_frameSelRight, subst_prescribed]]
  ipra_enter [hlt, hp] with [hm, hrk, full, back]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (frameSelProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hrk.wk full.wk back.wk
      (.andI (prescribed_nonzero f_aux _ _) (prescribed_at f_aux (Syn.shift x) (Syn.shift N) hp.wk Prf.hyp0))
      (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (frameSelProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hrk.wk full.wk back.wk
      (.andI (prescribed_nonzero f_aux _ _) (prescribed_outside f_aux (Syn.shift x) (Syn.shift N) hp.wk Prf.hyp0))
      (row.andE₂.wk.impE Prf.hyp0)))

#print axioms weightedTail_of_eq_value
#print axioms weightedTail_mul_of_sum_val
#print axioms onFrame_of_fitsTail_leftInverse
#print axioms selRight_short_of_frame
#print axioms selLeft_short_of_frame
#print axioms selLeft_splitLeft_columns
#print axioms selRight_splitLeft_columns
#print axioms selRight_splitRight_columns
#print axioms selLeft_splitRight_columns
#print axioms frameSelTest_to_weightedGramPrice
#print axioms frameSelProbe_to_columnShift
#print axioms frameSelGramChecks_to_columnShift

end LeanProofs.IPRA.Analysis.FrameSelectionTableCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (5 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.FrameSelectionTableCertificates
  (frameSelGramChecks frameSelGramChecks_to_columnShift frameSelLeft frameSelRight)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalFullRankSolver (fullColumns)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matEq matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `(left, right, entryDegree)` with frame-selected split-buffer tables. -/
def withFrameSelTables (a : CorrectedGramData n)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out : PTm n) : CorrectedGramData n :=
  { a with
    left := frameSelLeft a.modulus a.degree a.left D_P B₀_P Y_P R_fr L_fr
      (prescribed f_aux x N) a.rowCount a.columnCount m_fr r a.entryDegree d_out
    right := frameSelRight a.modulus a.degree a.right D_Q B₀_Q Y_Q R_fr L_fr G m_G
      (prescribed f_aux x N) a.rowCount a.columnCount m_fr r a.entryDegree d_out
    entryDegree := d_out }

/-- Frame-selection split-buffer Gram certificate on `a`. -/
def frameSelGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c_sc : PTm 1)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G : PTm n)
    (u_D u_P u_Q f_aux : ZT 2) (r d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.FrameSelectionTableCertificates.frameSelGramChecks
    a_zb E_I c_sc u_D u_P u_Q f_aux r a.modulus a.degree a.left a.right
    D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G
    a.rowCount a.columnCount a.entryDegree d_out S_sc N x

/-- 13. Joint `nonzero` and `signedBounds` for frame-selected split-buffer tables. -/
theorem frameSel_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z f_aux : ZT 2)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G r d_out S_sc N C : PTm 1)
    (u_D u_P u_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (full : Δ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Δ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hD_rk : Δ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.frameSelGramChecks a_zb (fees I_zb one a.degree) S_sc
      D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G u_D u_P u_Q f_aux r d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (prescribed f_G (var 0) N) (prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (prescribed_nonzero f_G (var 0) N) (prescribed_nonzero f_Z (var 0) N)
    (frameSelGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D u_P u_Q f_aux
      r a.modulus a.degree a.left a.right D_P B₀_P Y_P D_Q B₀_Q Y_Q
      F_fr H_fr R_fr m_fr L_fr G m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
      hm hr full back hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 14. Exact-fee `S = one` specialization (no `hG_chk`, `hZ_chk`, `d_mid`, `hmd`, `B_P/B_Q`, `X_P/X_Q`, `w_P/w_Q`). -/
theorem frameSel_exactPrescribed_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_aux : ZT 2)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G r d_out N C : PTm 1)
    (u_D u_P u_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (full : Δ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Δ ⊢[PRAAx] matEq F_fr (matMul H_fr R_fr m_fr L_fr m_fr) m_fr m_fr)
    (hD_rk : Δ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.frameSelGramChecks a_zb (fees I_zb one a.degree) one
      D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G u_D u_P u_Q f_aux r d_out one N (var 0)) :
    let fm := a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.frameSel_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree)) f_aux
    D_P B₀_P Y_P D_Q B₀_Q Y_Q F_fr H_fr R_fr m_fr L_fr G m_G r d_out one N C u_D u_P u_Q
    hN hm hr full back hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 15. Nonvanishing of `((withFrameSelTables ...).withPrescribedScalars ...).q r`. -/
theorem frameSel_q_nonzero (a : CorrectedGramData n)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G : PTm n) (f_aux f_G f_Z : ZT 2) (x N r d_out : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).fullRankOf
      (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).D) :
    let fm := a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out
    Γ ⊢[PRAAx] nonzero ((fm.withPrescribedScalars f_G f_Z x N).q r) :=
  (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).prescribedScalars_q_nonzero
    f_G f_Z x N r hm hD_rk

/-- 16. All three factor `norms` for frame-selected split-buffer tables. -/
theorem frameSelPrescribed_norms_of_strict (a : CorrectedGramData n)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G : PTm n) (f_aux f_G f_Z : ZT 2)
    (x N r d_out D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).prescribedScalars_norms_of_strict
    f_G f_Z x N r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 17. Logarithmic bound for frame-selected split-buffer tables. -/
theorem frameSelPrescribed_log_of_strict (a : CorrectedGramData n)
    (D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G : PTm n) (f_aux f_G f_Z : ZT 2)
    (x N r d_out P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).fullRankOf
      (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withFrameSelTables D_P B₀_P Y_P D_Q B₀_Q Y_Q R_fr m_fr L_fr G m_G f_aux x N r d_out).prescribedScalars_log_of_strict
    f_G f_Z x N r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

#print axioms frameSel_and_prescribedScalars_settled_at
#print axioms frameSel_exactPrescribed_settled_at
#print axioms frameSel_q_nonzero
#print axioms frameSelPrescribed_norms_of_strict
#print axioms frameSelPrescribed_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
