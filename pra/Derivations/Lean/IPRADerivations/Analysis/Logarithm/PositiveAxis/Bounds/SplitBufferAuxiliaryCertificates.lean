import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DiagonalCorrectionTableCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalFrameWeights
import IPRADerivations.Foundations.SplitBufferAndFrameProductBudgets

/-! # Split-buffer complementary auxiliary and frame-product Gram certificates

Zero-`GRH` module at arbitrary arity `n` extending
`DiagonalCorrectionTableCertificates` with complementary split-buffer auxiliary
polynomials (`RationalIntegralColumns.auxiliary_buffer` and
`auxiliary_reciprocal`) and frame-product transport
(`RationalGraphColumns.product_onFrame`):
1. Defines `splitLeft` (`X_P := buffer c d`) and `splitRight`
   (`X_Q := scaledBuffer G m_G (reciprocal c) d`), eliminating separate
   auxiliary polynomials `(X_P, X_Q)` and separate auxiliary weights `(w_P, w_Q)`
   in favor of a single prescribed scalar `c_aux := prescribed f_c x N`.
2. Converts a 13-conjunct graph-basis certificate (`splitAuxGramChecks` — zero
   `integralRect`, zero `X_P/X_Q`, zero `w_P/w_Q`) directly into
   `RationalWeightedGram.columns`, `RationalWeightedGramPrice.test`, and
   `columnShiftGramChecks`.
3. Bridges directly into `CorrectedGramData.withSplitAuxTables`,
   `splitAux_predDegree_settled_at`, and `splitAux_exact_predDegree_settled_at`
   (eliminating `integralRect`, `hmd`, `X_P/X_Q`, `w_P/w_Q`, `hG_chk`, and
   `hZ_chk` at `S_sc = one`).

Structured into two namespaces matching Waves 25–41:
1. `LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CompressedTableCertificates
  (columns_compressed)
open _root_.LeanProofs.IPRA.Analysis.DiagonalCorrectionTableCertificates
  (compressedDiag diagCorrMixed diagCorrMixed_columns diag_changed_short_of_fits subst_diagCorrMixed)
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTail_to_weightedTail)
open _root_.LeanProofs.IPRA.Analysis.PrefixScaledTableCertificates (measured_graph_short)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalConstantMatrix (buffer subst_buffer)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (reciprocal subst_reciprocal)
open _root_.LeanProofs.IPRA.Analysis.RationalFullRankSolver (fullColumns)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (S changeTable onFrame product_onFrame response spec subst_S)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integral_of_integer)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (auxiliary auxiliary_buffer auxiliary_reciprocal subst_weightedTail weightedTail weighted_at)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (integralRect matEq matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalMixedColumns (mixed mixed_columns)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal (weighted_product_tail)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialMatrix (product)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed prescribed_at prescribed_nonzero prescribed_outside
   ratio subst_prescribed value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows
  (scaledBuffer subst_scaledBuffer weighted_compressed_tail)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGram (columns)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedGramPrice (test)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits reciprocal_value)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (columnShiftGramChecks columnShiftProbe columnShiftRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: `splitLeft`, `splitRight`, and 13-conjunct split-buffer checks
-- ============================================================================

/-- Diagonal-corrected left table using the constant auxiliary buffer `buffer c d`. -/
def splitLeft (F m P Y_P B_P c h t_P r k e d d_out : PTm n) : PTm n :=
  diagCorrMixed F m P Y_P B_P (buffer c d) h t_P r k e d d_out

ipra_subst splitLeft [subst_diagCorrMixed, subst_buffer]

/-- Diagonal-corrected right table using the complementary scaled buffer
`scaledBuffer G m_G (reciprocal c) d`. -/
def splitRight (F m Q Y_Q B_Q G m_G c h t_Q r k e d d_out : PTm n) : PTm n :=
  diagCorrMixed F m Q Y_Q B_Q (scaledBuffer G m_G (reciprocal c) d) h t_Q r k e d d_out

ipra_subst splitRight [subst_diagCorrMixed, subst_scaledBuffer, subst_reciprocal]

/-- 13-conjunct graph-basis pointwise test (no `integralRect`, no `X_P/X_Q`, no `w_P/w_Q`). -/
def splitAuxTest (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G h t_P t_Q k e d S_sc : PTm n)
    (u v_P v_Q z_c g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  fitsTail p (changeTable P (S W_P L_P r) h r r e) h zero r e u ⋏
  zle (ZT.ofNat zero) v_P ⋏
  fits p Y_P (succ d) v_P ⋏
  fitsTail p P h zero t_P e (u - v_P) ⋏
  fitsTail p (changeTable Q (S W_Q L_Q r) h r r e) h zero r e u ⋏
  zle (ZT.ofNat zero) v_Q ⋏
  fits p Y_Q (succ d) v_Q ⋏
  fitsTail p Q h zero t_Q e (u - v_Q) ⋏
  fitsTail p P h r k e z_c ⋏
  fitsTail p Q h r k e (-z_c) ⋏
  coefficients p G m_G ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

def splitAuxProbe
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q z_c g : ZT n) : Fm PTm n :=
  gramException p F m
    (splitLeft F m P Y_P (S W_P L_P r) c_aux h t_P r k e d d_out)
    (splitRight F m Q Y_Q (S W_Q L_Q r) G m_G c_aux h t_Q r k e d d_out)
    h k d_out g ⟶
    splitAuxTest p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G h t_P t_Q k e d S_sc u v_P v_Q z_c g

def splitAuxNetRow (a E_I : ZB) (c_sc : PTm 1)
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux h t_P t_Q k e d d_out S_sc N x : PTm n)
    (u v_P v_Q z_c : ZT n) : Fm PTm n :=
  (lt p N ⟶ splitAuxProbe p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux
    h t_P t_Q k e d d_out S_sc u v_P v_Q z_c (gramNetExponent a E_I c_sc p x)) ⋏
  (le N p ⟶ splitAuxProbe p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux
    h t_P t_Q k e d d_out S_sc u v_P v_Q (ZT.ofNat zero) (ZT.ofNat zero))

/-- Graph-basis split-buffer Gram certificate using `c_aux := prescribed f_c x N`. -/
def splitAuxGramChecks (a E_I : ZB) (c_sc : PTm 1) (u_D v_P v_Q f_c : ZT 2)
    (r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G h t_P t_Q k e d d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (splitLeft (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r))
        (prescribed f_c (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift t_P) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (splitRight (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r))
        (Syn.shift G) (Syn.shift m_G)
        (prescribed f_c (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift t_Q) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    splitAuxNetRow a E_I c_sc (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift P) (Syn.shift Q) (Syn.shift Y_P) (Syn.shift Y_Q)
      (Syn.shift W_P) (Syn.shift L_P) (Syn.shift W_Q) (Syn.shift L_Q)
      (Syn.shift G) (Syn.shift m_G)
      (prescribed f_c (Syn.shift x) (Syn.shift N))
      (Syn.shift h) (Syn.shift t_P) (Syn.shift t_Q) (Syn.shift k)
      (Syn.shift e) (Syn.shift d) (Syn.shift d_out) (Syn.shift S_sc)
      (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (v_P.subst ![var 0, Syn.shift x])
      (v_Q.subst ![var 0, Syn.shift x])
      (f_c.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Convert `fitsTail p A h k l e z` into `weightedTail p c A h k l e` for any `c` with `v_p(c) = z`. -/
theorem fitsTail_to_weightedTail_of_val (p c A h k l e : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z)
    (src : Γ ⊢[PRAAx] fitsTail p A h k l e z) :
    Γ ⊢[PRAAx] weightedTail p c A h k l e := by
  have wt := fitsTail_to_weightedTail p A h k l e z hp src
  unfold weightedTail _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns.weightedRow
  ipra_enter [hi, hj, hlow] with [hp, hc, wt]
    using [_root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
      _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.subst_nonzero,
      _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.subst_value,
      subst_weightedTail,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients,
      _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms.subst_cell]
  exact (coefficients_iff_exponent _ _ hp hc).iffMpr
    ((coefficients_iff_exponent _ _ hp (value_ratio _ _ _ hp)).iffMp (weighted_at wt hi hj hlow))

/-- 2. Constant auxiliary buffer `buffer c d` clears the tail of `compressedDiag` whenever `t ≤ r`. -/
theorem diag_auxiliary_buffer_of_fitsTail (p c F m A Y h t r k e d : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (ht : Γ ⊢[PRAAx] le t r)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e z) :
    Γ ⊢[PRAAx] auxiliary p (compressedDiag F m A Y h t k e d) (buffer c d) h r k d :=
  auxiliary_buffer hp hc.andE₁
    (weighted_compressed_tail d hp hm hf
      (weighted_product_tail Y hp ht
        (weighted_compressed_tail d hp hm hf
          (fitsTail_to_weightedTail_of_val p c A h r k e z hp hc htail))))

/-- 3. Complementary scaled buffer `scaledBuffer G m_G (reciprocal c) d` clears the tail of `compressedDiag`. -/
theorem diag_auxiliary_reciprocal_of_fitsTail (p c F m A Y G m_G h t r k e d : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m) (ht : Γ ⊢[PRAAx] le t r)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z)
    (hG : Γ ⊢[PRAAx] coefficients p G m_G)
    (htail : Γ ⊢[PRAAx] fitsTail p A h r k e (-z)) :
    Γ ⊢[PRAAx] auxiliary p (compressedDiag F m A Y h t k e d)
      (scaledBuffer G m_G (reciprocal c) d) h r k d :=
  auxiliary_reciprocal hp hc.andE₁
    (weighted_compressed_tail d hp hm hf
      (weighted_product_tail Y hp ht
        (weighted_compressed_tail d hp hm hf
          (fitsTail_to_weightedTail_of_val p (reciprocal c) A h r k e (-z) hp
            (reciprocal_value hp hc) htail))))
    hG

/-- 4. Weighted Gram columns for `splitLeft`. -/
theorem splitLeft_columns (p c F m P Y_P B_P h t_P r k e d d_out : PTm n) (u v_P z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (htP : Γ ⊢[PRAAx] le t_P r) (hrk : Γ ⊢[PRAAx] le r k)
    (hBP : Γ ⊢[PRAAx] integralRect p B_P r r)
    (hPs : Γ ⊢[PRAAx] fitsTail p (changeTable P B_P h r r e) h zero r e u)
    (hvP : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v_P)
    (hYP : Γ ⊢[PRAAx] fits p Y_P (succ d) v_P)
    (hPc : Γ ⊢[PRAAx] fitsTail p P h zero t_P e (u - v_P))
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hPt : Γ ⊢[PRAAx] fitsTail p P h r k e z_c) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (splitLeft F m P Y_P B_P c h t_P r k e d d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (diag_changed_short_of_fits p F m P Y_P B_P h t_P r k e d u v_P
        hp hm hmd hf htP hrk hBP hPs hvP hYP hPc)
      (diag_auxiliary_buffer_of_fitsTail p c F m P Y_P h t_P r k e d z_c
        hp hm hf htP hc hPt))

/-- 5. Weighted Gram columns for `splitRight`. -/
theorem splitRight_columns (p c F m Q Y_Q B_Q G m_G h t_Q r k e d d_out : PTm n) (u v_Q z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (hBQ : Γ ⊢[PRAAx] integralRect p B_Q r r)
    (hQs : Γ ⊢[PRAAx] fitsTail p (changeTable Q B_Q h r r e) h zero r e u)
    (hvQ : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v_Q)
    (hYQ : Γ ⊢[PRAAx] fits p Y_Q (succ d) v_Q)
    (hQc : Γ ⊢[PRAAx] fitsTail p Q h zero t_Q e (u - v_Q))
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hG : Γ ⊢[PRAAx] coefficients p G m_G)
    (hQt : Γ ⊢[PRAAx] fitsTail p Q h r k e (-z_c)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (splitRight F m Q Y_Q B_Q G m_G c h t_Q r k e d d_out) h k d_out :=
  columns_compressed _ _ _ _ _ _ _ _ _ _ hp hm hf
    (mixed_columns hp hrk
      (diag_changed_short_of_fits p F m Q Y_Q B_Q h t_Q r k e d u v_Q
        hp hm hmd hf htQ hrk hBQ hQs hvQ hYQ hQc)
      (diag_auxiliary_reciprocal_of_fitsTail p c F m Q Y_Q G m_G h t_Q r k e d z_c
        hp hm hf htQ hc hG hQt))

/-- 6. Graph-basis `splitLeft` columns discharging `integralRect` automatically. -/
theorem graph_splitLeft_columns (p c F m P Y_P W_P L_P h t_P r k e d d_out : PTm n) (u v_P z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (htP : Γ ⊢[PRAAx] le t_P r) (hrk : Γ ⊢[PRAAx] le r k)
    (hPs : Γ ⊢[PRAAx] fitsTail p (changeTable P (S W_P L_P r) h r r e) h zero r e u)
    (hvP : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v_P)
    (hYP : Γ ⊢[PRAAx] fits p Y_P (succ d) v_P)
    (hPc : Γ ⊢[PRAAx] fitsTail p P h zero t_P e (u - v_P))
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hPt : Γ ⊢[PRAAx] fitsTail p P h r k e z_c) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (splitLeft F m P Y_P (S W_P L_P r) c h t_P r k e d d_out) h k d_out :=
  splitLeft_columns p c F m P Y_P (S W_P L_P r) h t_P r k e d d_out u v_P z_c
    hp hm hmd hf htP hrk (integral_of_integer hp (spec W_P L_P r).andE₁)
    hPs hvP hYP hPc hc hPt

/-- 7. Graph-basis `splitRight` columns discharging `integralRect` automatically. -/
theorem graph_splitRight_columns (p c F m Q Y_Q W_Q L_Q G m_G h t_Q r k e d d_out : PTm n)
    (u v_Q z_c : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (hQs : Γ ⊢[PRAAx] fitsTail p (changeTable Q (S W_Q L_Q r) h r r e) h zero r e u)
    (hvQ : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v_Q)
    (hYQ : Γ ⊢[PRAAx] fits p Y_Q (succ d) v_Q)
    (hQc : Γ ⊢[PRAAx] fitsTail p Q h zero t_Q e (u - v_Q))
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z_c)
    (hG : Γ ⊢[PRAAx] coefficients p G m_G)
    (hQt : Γ ⊢[PRAAx] fitsTail p Q h r k e (-z_c)) :
    Γ ⊢[PRAAx] columns p (ratio p u.pos u.neg) r
      (splitRight F m Q Y_Q (S W_Q L_Q r) G m_G c h t_Q r k e d d_out) h k d_out :=
  splitRight_columns p c F m Q Y_Q (S W_Q L_Q r) G m_G h t_Q r k e d d_out u v_Q z_c
    hp hm hmd hf htQ hrk (integral_of_integer hp (spec W_Q L_Q r).andE₁)
    hQs hvQ hYQ hQc hc hG hQt

/-- 8. Frame-product composition transported to a graph-changed short-column `weightedTail`. -/
theorem product_measured_graph_short (p a b A T D B₀ F_fr R H h l m_fr L r d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (full : Γ ⊢[PRAAx] fullColumns F_fr m_fr m_fr)
    (back : Γ ⊢[PRAAx] matEq F_fr (matMul H R m_fr L m_fr) m_fr m_fr)
    (hi : Γ ⊢[PRAAx] integralRect p H m_fr L)
    (act : Γ ⊢[PRAAx] response A (product T D d h l m_fr) B₀ h m_fr r (d + d))
    (outer : Γ ⊢[PRAAx] weightedTail p a T h zero l d)
    (inner : Γ ⊢[PRAAx] onFrame p b D F_fr l m_fr d) :
    Γ ⊢[PRAAx] weightedTail p (multiply a b)
      (changeTable A (S (matMul R B₀ L m_fr r) L r) h r r (d + d)) h zero r (d + d) :=
  measured_graph_short p (multiply a b) A (product T D d h l m_fr) B₀ F_fr R H h m_fr L r (d + d)
    hp full back hi act (product_onFrame hp outer inner)

/-- 9. Convert `splitAuxTest` into `RationalWeightedGramPrice.test` on `(splitLeft, splitRight)`. -/
theorem splitAuxTest_to_weightedGramPrice
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q z_c g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (hc : Γ ⊢[PRAAx] nonzero c_aux ⋏ ZT.eq (value p c_aux) z_c)
    (src : Γ ⊢[PRAAx] splitAuxTest p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G
      h t_P t_Q k e d S_sc u v_P v_Q z_c g) :
    Γ ⊢[PRAAx] test p r F m
      (splitLeft F m P Y_P (S W_P L_P r) c_aux h t_P r k e d d_out)
      (splitRight F m Q Y_Q (S W_Q L_Q r) G m_G c_aux h t_Q r k e d d_out)
      h k d_out S_sc u g := by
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
  have r9 := r8.andE₂
  have hPt := r9.andE₁
  have r10 := r9.andE₂
  have hQt := r10.andE₁
  have r11 := r10.andE₂
  have hG := r11.andE₁
  have hsh := r11.andE₂
  exact .andI (.andI hF (.andI
    (graph_splitLeft_columns p c_aux F m P Y_P W_P L_P h t_P r k e d d_out u v_P z_c
      hp hm hmd hF htP hrk hPs hvP hYP hPc hc hPt)
    (graph_splitRight_columns p c_aux F m Q Y_Q W_Q L_Q G m_G h t_Q r k e d d_out u v_Q z_c
      hp hm hmd hF htQ hrk hQs hvQ hYQ hQc hc hG hQt))) hsh

/-- 10. Convert `splitAuxProbe` into `columnShiftProbe` on `(splitLeft, splitRight)`. -/
theorem splitAuxProbe_to_columnShift
    (p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux h t_P t_Q k e d d_out S_sc : PTm n)
    (u v_P v_Q z_c g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (hc : Γ ⊢[PRAAx] nonzero c_aux ⋏ ZT.eq (value p c_aux) z_c)
    (src : Γ ⊢[PRAAx] splitAuxProbe p r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G c_aux
      h t_P t_Q k e d d_out S_sc u v_P v_Q z_c g) :
    Γ ⊢[PRAAx] columnShiftProbe p r F m
      (splitLeft F m P Y_P (S W_P L_P r) c_aux h t_P r k e d d_out)
      (splitRight F m Q Y_Q (S W_Q L_Q r) G m_G c_aux h t_Q r k e d d_out)
      h k d_out S_sc u g :=
  .impI (splitAuxTest_to_weightedGramPrice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp.wk hm.wk hmd.wk htP.wk htQ.wk hrk.wk hc.wk (src.wk.impE Prf.hyp0))

/-- 11. Convert `splitAuxGramChecks` into `columnShiftGramChecks` on `(splitLeft, splitRight)`. -/
theorem splitAuxGramChecks_to_columnShift (a E_I : ZB) (c_sc : PTm 1)
    (u_D v_P v_Q f_c : ZT 2)
    (r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G h t_P t_Q k e d d_out S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m (succ d))
    (htP : Γ ⊢[PRAAx] le t_P r) (htQ : Γ ⊢[PRAAx] le t_Q r) (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] splitAuxGramChecks a E_I c_sc u_D v_P v_Q f_c
      r F m P Q Y_P Y_Q W_P L_P W_Q L_Q G m_G h t_P t_Q k e d d_out S_sc N x) :
    Γ ⊢[PRAAx] columnShiftGramChecks a E_I c_sc u_D r F m
      (splitLeft F m P Y_P (S W_P L_P r) (prescribed f_c x N) h t_P r k e d d_out)
      (splitRight F m Q Y_Q (S W_Q L_Q r) G m_G (prescribed f_c x N) h t_Q r k e d d_out)
      h k d_out S_sc N x := by
  unfold columnShiftGramChecks columnShiftRow
  rw [show Syn.shift (splitLeft F m P Y_P (S W_P L_P r) (prescribed f_c x N) h t_P r k e d d_out) =
      splitLeft (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Y_P)
        (S (Syn.shift W_P) (Syn.shift L_P) (Syn.shift r))
        (prescribed f_c (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift t_P) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out) by
      simp only [Syn.shift, subst_splitLeft, subst_S, subst_prescribed],
    show Syn.shift (splitRight F m Q Y_Q (S W_Q L_Q r) G m_G (prescribed f_c x N) h t_Q r k e d d_out) =
      splitRight (Syn.shift F) (Syn.shift m) (Syn.shift Q) (Syn.shift Y_Q)
        (S (Syn.shift W_Q) (Syn.shift L_Q) (Syn.shift r))
        (Syn.shift G) (Syn.shift m_G)
        (prescribed f_c (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift t_Q) (Syn.shift r) (Syn.shift k)
        (Syn.shift e) (Syn.shift d) (Syn.shift d_out) by
      simp only [Syn.shift, subst_splitRight, subst_S, subst_prescribed]]
  ipra_enter [hlt, hp] with [hm, hmd, htP, htQ, hrk]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (splitAuxProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hmd.wk htP.wk htQ.wk hrk.wk
      (.andI (prescribed_nonzero f_c _ _) (prescribed_at f_c (Syn.shift x) (Syn.shift N) hp.wk Prf.hyp0))
      (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (splitAuxProbe_to_columnShift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp.wk hm.wk hmd.wk htP.wk htQ.wk hrk.wk
      (.andI (prescribed_nonzero f_c _ _) (prescribed_outside f_c (Syn.shift x) (Syn.shift N) hp.wk Prf.hyp0))
      (row.andE₂.wk.impE Prf.hyp0)))

#print axioms fitsTail_to_weightedTail_of_val
#print axioms diag_auxiliary_buffer_of_fitsTail
#print axioms diag_auxiliary_reciprocal_of_fitsTail
#print axioms splitLeft_columns
#print axioms splitRight_columns
#print axioms graph_splitLeft_columns
#print axioms graph_splitRight_columns
#print axioms product_measured_graph_short
#print axioms splitAuxTest_to_weightedGramPrice
#print axioms splitAuxProbe_to_columnShift
#print axioms splitAuxGramChecks_to_columnShift

end LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates
  (negFeeProfile prescribedBelowChecks prescribedRatioCap prescribed_exact_below)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns (S)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero prescribed)
open _root_.LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates
  (splitAuxGramChecks splitAuxGramChecks_to_columnShift splitLeft splitRight)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.CompressedDegreeBudgets (le_succ_pred_of_one_le)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `(left, right, entryDegree)` with graph-basis split-buffer diagonal-corrected tables. -/
def withSplitAuxTables (a : CorrectedGramData n)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G : PTm n) (f_c : ZT 2) (x N : PTm n)
    (t_P t_Q r d_mid d_out : PTm n) : CorrectedGramData n :=
  { a with
    left := splitLeft a.modulus a.degree a.left Y_P (S W_P L_P r)
      (prescribed f_c x N) a.rowCount t_P r a.columnCount a.entryDegree d_mid d_out
    right := splitRight a.modulus a.degree a.right Y_Q (S W_Q L_Q r) G m_G
      (prescribed f_c x N) a.rowCount t_Q r a.columnCount a.entryDegree d_mid d_out
    entryDegree := d_out }

/-- Graph-basis split-buffer Gram certificate on `a`. -/
def splitAuxGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c_sc : PTm 1)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G : PTm n) (u_D v_P v_Q f_c : ZT 2)
    (t_P t_Q r d_mid d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.SplitBufferAuxiliaryCertificates.splitAuxGramChecks
    a_zb E_I c_sc u_D v_P v_Q f_c r a.modulus a.degree a.left a.right
    Y_P Y_Q W_P L_P W_Q L_Q G m_G a.rowCount t_P t_Q a.columnCount a.entryDegree d_mid d_out S_sc N x

/-- 12. Joint `nonzero` and `signedBounds` for split-buffer diagonal-corrected tables. -/
theorem splitAux_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z f_c : ZT 2)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G t_P t_Q r d_mid d_out S_sc N C : PTm 1)
    (u_D v_P v_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hmd : Δ ⊢[PRAAx] le a.degree (succ d_mid))
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r d_mid d_out).fullRankOf
      (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r d_mid d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.splitAuxGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q W_P L_P W_Q L_Q G m_G u_D v_P v_Q f_c t_P t_Q r d_mid d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r d_mid d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r d_mid d_out
  exact fm.columnShiftGram_and_constScalars_settled_at a_zb I_zb G_zb Z_zb
    (prescribed f_G (var 0) N) (prescribed f_Z (var 0) N)
    r S_sc N C u_D hN hm hr hD_rk
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_G (var 0) N)
    (_root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation.prescribed_nonzero f_Z (var 0) N)
    (splitAuxGramChecks_to_columnShift a_zb (fees I_zb one a.degree) S_sc u_D v_P v_Q f_c
      r a.modulus a.degree a.left a.right Y_P Y_Q W_P L_P W_Q L_Q G m_G
      a.rowCount t_P t_Q a.columnCount a.entryDegree d_mid d_out S_sc N (var 0)
      hm hmd htP htQ hr hD_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees G_zb one a.degree) f_G S_sc N (var 0) hG_chk)
    (_root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates.prescribed_scalarValChecks
      (fees Z_zb one a.degree) f_Z S_sc N (var 0) hZ_chk)

/-- 13. `predDegree` specialization (`d_mid := pred a.degree`, zero `hmd`, `integralRect`, `X_P/X_Q`, `w_P/w_Q`). -/
theorem splitAux_predDegree_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z f_c : ZT 2)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G t_P t_Q r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r (pred a.degree) d_out).fullRankOf
      (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r (pred a.degree) d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.splitAuxGramChecks a_zb (fees I_zb one a.degree) S_sc
      Y_P Y_Q W_P L_P W_Q L_Q G m_G u_D v_P v_Q f_c t_P t_Q r (pred a.degree) d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r (pred a.degree) d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree :=
  a.splitAux_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb f_G f_Z f_c
    Y_P Y_Q W_P L_P W_Q L_Q G m_G t_P t_Q r (pred a.degree) d_out S_sc N C
    u_D v_P v_Q hN hm (le_succ_pred_of_one_le a.degree hm) htP htQ hr hD_rk hD_chk hG_chk hZ_chk

/-- 14. Exact-fee `S = one` `predDegree` specialization (zero `hG_chk`, `hZ_chk`, `hmd`, `integralRect`, `X_P/X_Q`, `w_P/w_Q`). -/
theorem splitAux_exact_predDegree_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_c : ZT 2)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G t_P t_Q r d_out N C : PTm 1)
    (u_D v_P v_Q : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (htP : Δ ⊢[PRAAx] le t_P r) (htQ : Δ ⊢[PRAAx] le t_Q r) (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hD_rk : Δ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r (pred a.degree) d_out).fullRankOf
      (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r (pred a.degree) d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.splitAuxGramChecks a_zb (fees I_zb one a.degree) one
      Y_P Y_Q W_P L_P W_Q L_Q G m_G u_D v_P v_Q f_c t_P t_Q r (pred a.degree) d_out one N (var 0)) :
    let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c (var 0) N t_P t_Q r (pred a.degree) d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars (negFeeProfile (fees G_zb one a.degree))
      (negFeeProfile (fees Z_zb one a.degree)) (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend one) N C (var 0)) C (fc.q r) one fm.degree :=
  a.splitAux_predDegree_settled_at a_zb I_zb G_zb Z_zb
    (negFeeProfile (fees G_zb one a.degree)) (negFeeProfile (fees Z_zb one a.degree)) f_c
    Y_P Y_Q W_P L_P W_Q L_Q G m_G t_P t_Q r d_out one N C u_D v_P v_Q
    hN hm htP htQ hr hD_rk hD_chk
    (prescribed_exact_below (fees G_zb one a.degree) N (var 0))
    (prescribed_exact_below (fees Z_zb one a.degree) N (var 0))

/-- 15. Nonvanishing of `((withSplitAuxTables ...).withPrescribedScalars ...).q r`. -/
theorem splitAux_q_nonzero (a : CorrectedGramData n)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G : PTm n) (f_c f_G f_Z : ZT 2) (x N t_P t_Q r d_mid d_out : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hD_rk : Γ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).fullRankOf
      (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).D) :
    let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out
    Γ ⊢[PRAAx] nonzero ((fm.withPrescribedScalars f_G f_Z x N).q r) :=
  (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).prescribedScalars_q_nonzero
    f_G f_Z x N r hm hD_rk

/-- 16. All three factor `norms` for split-buffer diagonal-corrected tables. -/
theorem splitAuxPrescribed_norms_of_strict (a : CorrectedGramData n)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G : PTm n) (f_c f_G f_Z : ZT 2)
    (x N t_P t_Q r d_mid d_out D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)))
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out
    Γ ⊢[PRAAx] (fm.withPrescribedScalars f_G f_Z x N).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).prescribedScalars_norms_of_strict
    f_G f_Z x N r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hG_cap hZ_cap

/-- 17. Logarithmic bound for split-buffer diagonal-corrected tables. -/
theorem splitAuxPrescribed_log_of_strict (a : CorrectedGramData n)
    (Y_P Y_Q W_P L_P W_Q L_Q G m_G : PTm n) (f_c f_G f_Z : ZT 2)
    (x N t_P t_Q r d_mid d_out P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)))
    (hD_rk : Γ ⊢[PRAAx] (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).fullRankOf
      (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).D)
    (hG_cap : Γ ⊢[PRAAx] prescribedRatioCap f_G
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).gammaDen N x)
    (hZ_cap : Γ ⊢[PRAAx] prescribedRatioCap f_Z
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).auxiliary r)).volumeDen N x) :
    let fm := a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out
    Γ ⊢[PRAAx] logBound ((fm.withPrescribedScalars f_G f_Z x N).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withSplitAuxTables Y_P Y_Q W_P L_P W_Q L_Q G m_G f_c x N t_P t_Q r d_mid d_out).prescribedScalars_log_of_strict
    f_G f_Z x N r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk hG_cap hZ_cap

#print axioms splitAux_and_prescribedScalars_settled_at
#print axioms splitAux_predDegree_settled_at
#print axioms splitAux_exact_predDegree_settled_at
#print axioms splitAux_q_nonzero
#print axioms splitAuxPrescribed_norms_of_strict
#print axioms splitAuxPrescribed_log_of_strict

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
