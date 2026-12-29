import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.MonicNormPlaceAndRootProductCertificates
import IPRADerivations.Analysis.Polynomials.Products.RationalAddressFilling
import IPRADerivations.Analysis.Polynomials.Products.RationalUnitContent
import IPRADerivations.Analysis.Polynomials.Products.RationalFrameQuotient
import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedWeights
import IPRADerivations.Foundations.AddressedDictionaryBudgets

/-! # Binary-dictionary and prefix-content addressed-table certificates

Zero-`GRH` module at arbitrary arity `n` extending
`MonicNormPlaceAndRootProductCertificates` and
`ScaledChangeAndSplitAuxCertificates` to replace row-by-row `fitsTail` checks
on `P` and `Q` with constant rational `integralRect` checks on `(E_P, E_Q)`
applied to binary-dictionary addressed polynomial vectors (`applyRows`), plus
prefix-content and compressed-change frame-quotient bridges.

Structured into two namespaces matching Waves 25–46:
1. `LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.FactorizedFinitePlaceCertificates
  (gramException gramNetExponent)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open _root_.LeanProofs.IPRA.Analysis.MixedTableColumnCertificates
  (fitsTail fitsTailRow subst_fitsTail subst_fitsTailRow)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale
  (applyRows binaryList content content_bound content_nonzero exponent
   exponent_binary inRange paid_table subst_applyRows weight weighted_apply)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (divide)
open _root_.LeanProofs.IPRA.Analysis.RationalGramDenominators (total)
open _root_.LeanProofs.IPRA.Analysis.RationalGraphColumns
  (changeTable onFrame onFrame_quotient weighted_compressed_change)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralBuffers
  (coefficients subst_coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegralColumns
  (weightedRow weightedTail weighted_at subst_weightedTail)
open _root_.LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialMatrix (product)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero prescribed ratio subst_nonzero subst_prescribed subst_value value value_ratio)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (compressedTable)
open _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal
  (coefficients_iff_exponent fits product_value)
open _root_.LeanProofs.IPRA.Analysis.ScaledChangeAndSplitAuxCertificates
  (scaledSplitGramChecks scaledSplitLeft scaledSplitNetRow scaledSplitProbe scaledSplitRight scaledSplitTest
   scaledSplitGramChecks_to_columnShift weaken_tail_of_val)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.AddressedDictionaryBudgets
  (lt_of_lt_of_le_nat zle_add_le_of_le_right zle_add_nonpos_right zle_add_nonpos_trans)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (stores)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: `binaryAddressedTest`, `binaryAddressedProbe`, `binaryAddressedGramChecks`
-- ============================================================================

/-- 9-conjunct test requiring only `integralRect` on `(E_P, B_P, E_Q, B_Q)` — zero
`fitsTail` checks on the polynomial tables `P` and `Q`. -/
def binaryAddressedTest (p r F m E_P E_Q B_P B_Q G m_G _h k N_P N_Q S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n) : Fm PTm n :=
  coefficients p F m ⋏
  integralRect p (scaleMat (ratio p (u - v_P).pos (u - v_P).neg) E_P k N_P) k N_P ⋏
  integralRect p (scaleMat (ratio p v_P.pos v_P.neg) B_P r r) r r ⋏
  integralRect p (scaleMat (ratio p (u - v_Q).pos (u - v_Q).neg) E_Q k N_Q) k N_Q ⋏
  integralRect p (scaleMat (ratio p v_Q.pos v_Q.neg) B_Q r r) r r ⋏
  fits p G m_G g_G ⋏
  zle (u - v_P) z_c ⋏
  zle (u - v_Q) (-z_c - g_G) ⋏
  zle (ZT.ofNat (S_sc * (r + r)) * u) g

/-- Pointwise Gram probe on binary-dictionary addressed tables `(applyRows E_P ..., applyRows E_Q ...)`. -/
def binaryAddressedProbe (f_P f_Q : PTm 2)
    (p r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G m_G c_aux h k e d_out S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n) : Fm PTm n :=
  gramException p F m
    (scaledSplitLeft F m (applyRows E_P L_P (inst2 f_P i_P y_P) h k N_P e) B_P c_aux h r k e d_out)
    (scaledSplitRight F m (applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) h k N_Q e) B_Q G m_G c_aux h r k e d_out)
    h k d_out g ⟶
    binaryAddressedTest p r F m E_P E_Q B_P B_Q G m_G h k N_P N_Q S_sc u v_P v_Q z_c g_G g

def binaryAddressedNetRow (a E_I : ZB) (c_sc : PTm 1) (f_P f_Q : PTm 2)
    (p r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G m_G c_aux h k e d_out S_sc N x : PTm n)
    (u v_P v_Q z_c g_G : ZT n) : Fm PTm n :=
  (lt p N ⟶ binaryAddressedProbe f_P f_Q p r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q
    B_P B_Q G m_G c_aux h k e d_out S_sc u v_P v_Q z_c g_G (gramNetExponent a E_I c_sc p x)) ⋏
  (le N p ⟶ binaryAddressedProbe f_P f_Q p r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q
    B_P B_Q G m_G c_aux h k e d_out S_sc u v_P v_Q (ZT.ofNat zero) g_G (ZT.ofNat zero))

/-- Global prime-bounded Gram certificate on binary-dictionary addressed tables. -/
def binaryAddressedGramChecks (a E_I : ZB) (c_sc : PTm 1) (u_D v_P v_Q f_aux g_G : ZT 2)
    (f_P f_Q : PTm 2)
    (r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G m_G h k e d_out S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (total (Syn.shift F) (Syn.shift m)
      (scaledSplitLeft (Syn.shift F) (Syn.shift m)
        (applyRows (Syn.shift E_P) (Syn.shift L_P) (inst2 f_P (Syn.shift i_P) (Syn.shift y_P))
          (Syn.shift h) (Syn.shift k) (Syn.shift N_P) (Syn.shift e))
        (Syn.shift B_P) (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift e) (Syn.shift d_out))
      (scaledSplitRight (Syn.shift F) (Syn.shift m)
        (applyRows (Syn.shift E_Q) (Syn.shift L_Q) (inst2 f_Q (Syn.shift i_Q) (Syn.shift y_Q))
          (Syn.shift h) (Syn.shift k) (Syn.shift N_Q) (Syn.shift e))
        (Syn.shift B_Q) (Syn.shift G) (Syn.shift m_G)
        (prescribed f_aux (Syn.shift x) (Syn.shift N))
        (Syn.shift h) (Syn.shift r) (Syn.shift k) (Syn.shift e) (Syn.shift d_out))
      (Syn.shift h) (Syn.shift k) (Syn.shift d_out))) ⟶
    prime (var 0) ⟶
    binaryAddressedNetRow a E_I c_sc f_P f_Q (var 0) (Syn.shift r) (Syn.shift F) (Syn.shift m)
      (Syn.shift E_P) (Syn.shift L_P) (Syn.shift i_P) (Syn.shift y_P) (Syn.shift N_P)
      (Syn.shift E_Q) (Syn.shift L_Q) (Syn.shift i_Q) (Syn.shift y_Q) (Syn.shift N_Q)
      (Syn.shift B_P) (Syn.shift B_Q) (Syn.shift G) (Syn.shift m_G)
      (prescribed f_aux (Syn.shift x) (Syn.shift N))
      (Syn.shift h) (Syn.shift k) (Syn.shift e) (Syn.shift d_out) (Syn.shift S_sc)
      (Syn.shift N) (Syn.shift x)
      (u_D.subst ![var 0, Syn.shift x])
      (v_P.subst ![var 0, Syn.shift x])
      (v_Q.subst ![var 0, Syn.shift x])
      (f_aux.subst ![var 0, Syn.shift x])
      (g_G.subst ![var 0, Syn.shift x]))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Convert `weightedTail` to `fitsTail` along a valuation equality `v_p(c) = z`. -/
theorem weightedTail_to_fitsTail (p c A h k l e : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) z)
    (src : Γ ⊢[PRAAx] weightedTail p c A h k l e) :
    Γ ⊢[PRAAx] fitsTail p A h k l e z := by
  unfold fitsTail fitsTailRow
  ipra_enter [hi, hj, hlow] with [hp, hc, src]
    using [subst_prime, subst_nonzero, subst_value, subst_weightedTail,
      subst_fitsTail, subst_fitsTailRow, subst_cell,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients]
  exact (coefficients_iff_exponent _ _ hp hc).iffMp (weighted_at src hi hj hlow)

/-- 2. Restrict `weightedTail` on `[0, k)` to the prefix `[0, r)` when `r ≤ k`. -/
theorem weightedTail_prefix (p c A h r k e : PTm n)
    (hrk : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] weightedTail p c A h zero k e) :
    Γ ⊢[PRAAx] weightedTail p c A h zero r e := by
  unfold weightedTail weightedRow
  ipra_enter [hi, hj, hlow] with [hrk, src]
    using [subst_weightedTail, subst_cell,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients]
  exact weighted_at src hi (lt_of_lt_of_le_nat _ _ _ hj hrk) hlow

/-- 3. Restrict `weightedTail` on `[0, k)` to the suffix `[r, k)`. -/
theorem weightedTail_suffix (p c A h r k e : PTm n)
    (src : Γ ⊢[PRAAx] weightedTail p c A h zero k e) :
    Γ ⊢[PRAAx] weightedTail p c A h r k e := by
  unfold weightedTail weightedRow
  ipra_enter [hi, hj, _hlow] with [src]
    using [subst_weightedTail, subst_cell,
      _root_.LeanProofs.IPRA.Analysis.RationalWeightedLocal.subst_coefficients]
  exact weighted_at src hi hj (zero_le _)

/-- 4. Valuation equality for the optimal address-table weight `weight f L m y p d h k`. -/
theorem addressWeight_value (f : PTm 2) (L m y p d h k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (weight f L m y p d h k) ⋏
      ZT.eq (value p (weight f L m y p d h k)) (exponent f L m y p d h k) :=
  value_ratio p _ _ hp

/-- 5. For a nonempty binary dictionary `L`, `applyRows E L (inst2 f i_f y)` inherits the
exact valuation weight `w` of `E` alone, with zero extra valuation loss. -/
theorem binary_applyRows_weightedTail (f : PTm 2)
    (p E L i_f d_f y h k N_d e : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i_f d_f)
    (hbin : Γ ⊢[PRAAx] binaryList L (succ e))
    (he : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p w.pos w.neg) E k N_d) k N_d) :
    Γ ⊢[PRAAx] weightedTail p (ratio p w.pos w.neg)
      (applyRows E L (inst2 f i_f y) h k N_d e) h zero k e := by
  have pt := paid_table f L (succ e) y h N_d hp hi
  have wt := weighted_apply hp pt he
  have wv := value_ratio p w.pos w.neg hp
  have av := addressWeight_value f L (succ e) y p d_f h N_d hp
  have pv := product_value hp wv av
  have hle := zle_add_nonpos_right w _ (exponent_binary f y d_f h N_d hp hbin)
  exact weaken_tail_of_val p _ _ _ h zero k e _ w hp pv wv hle wt

/-- 6. For any prefix store `M` extending `L` with in-range addresses, `applyRows E M ...`
is cleared by `ratio p w.pos w.neg * content f L (succ e) y d_f h N_d`. -/
theorem prefix_applyRows_weightedTail (f : PTm 2)
    (p E M L i_f d_f y h k N_d e : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i_f d_f)
    (hs : Γ ⊢[PRAAx] stores M zero L)
    (hr : Γ ⊢[PRAAx] inRange f L y d_f h N_d)
    (he : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p w.pos w.neg) E k N_d) k N_d) :
    Γ ⊢[PRAAx] weightedTail p
      (multiply (ratio p w.pos w.neg) (content f L (succ e) y d_f h N_d))
      (applyRows E M (inst2 f i_f y) h k N_d e) h zero k e := by
  have pt := paid_table f M (succ e) y h N_d hp hi
  have wt := weighted_apply hp pt he
  have wv := value_ratio p w.pos w.neg hp
  have av := addressWeight_value f M (succ e) y p d_f h N_d hp
  have pv := product_value hp wv av
  have cv : Γ ⊢[PRAAx] nonzero (content f L (succ e) y d_f h N_d) ⋏
      ZT.eq (value p (content f L (succ e) y d_f h N_d))
        (value p (content f L (succ e) y d_f h N_d)) :=
    .andI (content_nonzero f L (succ e) y d_f h N_d) (ZT.derive rfl)
  have mv := product_value hp wv cv
  have hle := zle_add_le_of_le_right w _ _ (content_bound (succ e) hp hs hr)
  exact weaken_tail_of_val p _ _ _ h zero k e _ _ hp pv mv hle wt

/-- 7. Split `binary_applyRows_weightedTail` into prefix `fitsTail [0, r)` at weight `w`
and suffix `fitsTail [r, k)` at any larger weight `z_suf ≥ w`. -/
theorem binary_applyRows_fitsTail_split (f : PTm 2)
    (p E L i_f d_f y h r k N_d e : PTm n) (w z_suf : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k) (hi : Γ ⊢[PRAAx] lt i_f d_f)
    (hbin : Γ ⊢[PRAAx] binaryList L (succ e))
    (he : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p w.pos w.neg) E k N_d) k N_d)
    (hwz : Γ ⊢[PRAAx] zle w z_suf) :
    let A := applyRows E L (inst2 f i_f y) h k N_d e
    Γ ⊢[PRAAx] fitsTail p A h zero r e w ⋏ fitsTail p A h r k e z_suf := by
  have wt := binary_applyRows_weightedTail f p E L i_f d_f y h k N_d e w hp hi hbin he
  have wv := value_ratio p w.pos w.neg hp
  have zv := value_ratio p z_suf.pos z_suf.neg hp
  exact .andI
    (weightedTail_to_fitsTail p _ _ h zero r e w hp wv (weightedTail_prefix p _ _ h r k e hrk wt))
    (weightedTail_to_fitsTail p _ _ h r k e z_suf hp zv
      (weaken_tail_of_val p _ _ _ h r k e w z_suf hp wv zv hwz
        (weightedTail_suffix p _ _ h r k e wt)))

/-- 8. Convert `binaryAddressedTest` into `scaledSplitTest` on `(applyRows E_P ..., applyRows E_Q ...)`. -/
theorem binaryAddressedTest_to_scaledSplitTest (f_P f_Q : PTm 2)
    (p r F m E_P L_P i_P d_P y_P N_P E_Q L_Q i_Q d_Q y_Q N_Q B_P B_Q G m_G h k e S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (hiP : Γ ⊢[PRAAx] lt i_P d_P) (hbinP : Γ ⊢[PRAAx] binaryList L_P (succ e))
    (hiQ : Γ ⊢[PRAAx] lt i_Q d_Q) (hbinQ : Γ ⊢[PRAAx] binaryList L_Q (succ e))
    (src : Γ ⊢[PRAAx] binaryAddressedTest p r F m E_P E_Q B_P B_Q G m_G h k N_P N_Q S_sc
      u v_P v_Q z_c g_G g) :
    Γ ⊢[PRAAx] scaledSplitTest p r F m
      (applyRows E_P L_P (inst2 f_P i_P y_P) h k N_P e)
      (applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) h k N_Q e)
      B_P B_Q G m_G h k e S_sc u v_P v_Q z_c g_G g := by
  have hF := src.andE₁
  have r1 := src.andE₂
  have hEP := r1.andE₁
  have r2 := r1.andE₂
  have hBP := r2.andE₁
  have r3 := r2.andE₂
  have hEQ := r3.andE₁
  have r4 := r3.andE₂
  have hBQ := r4.andE₁
  have r5 := r4.andE₂
  have hG := r5.andE₁
  have r6 := r5.andE₂
  have hP_le := r6.andE₁
  have r7 := r6.andE₂
  have hQ_le := r7.andE₁
  have hsh := r7.andE₂
  have spP := binary_applyRows_fitsTail_split f_P p E_P L_P i_P d_P y_P h r k N_P e
    (u - v_P) z_c hp hrk hiP hbinP hEP hP_le
  have spQ := binary_applyRows_fitsTail_split f_Q p E_Q L_Q i_Q d_Q y_Q h r k N_Q e
    (u - v_Q) (-z_c - g_G) hp hrk hiQ hbinQ hEQ hQ_le
  exact .andI hF (.andI spP.andE₁ (.andI hBP (.andI spQ.andE₁ (.andI hBQ
    (.andI spP.andE₂ (.andI spQ.andE₂ (.andI hG hsh)))))))

/-- 9. Convert `binaryAddressedProbe` into `scaledSplitProbe`. -/
theorem binaryAddressedProbe_to_scaledSplitProbe (f_P f_Q : PTm 2)
    (p r F m E_P L_P i_P d_P y_P N_P E_Q L_Q i_Q d_Q y_Q N_Q B_P B_Q G m_G c_aux h k e d_out S_sc : PTm n)
    (u v_P v_Q z_c g_G g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] le r k)
    (hiP : Γ ⊢[PRAAx] lt i_P d_P) (hbinP : Γ ⊢[PRAAx] binaryList L_P (succ e))
    (hiQ : Γ ⊢[PRAAx] lt i_Q d_Q) (hbinQ : Γ ⊢[PRAAx] binaryList L_Q (succ e))
    (src : Γ ⊢[PRAAx] binaryAddressedProbe f_P f_Q p r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q
      B_P B_Q G m_G c_aux h k e d_out S_sc u v_P v_Q z_c g_G g) :
    Γ ⊢[PRAAx] scaledSplitProbe p r F m
      (applyRows E_P L_P (inst2 f_P i_P y_P) h k N_P e)
      (applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) h k N_Q e)
      B_P B_Q G m_G c_aux h k e d_out S_sc u v_P v_Q z_c g_G g :=
  .impI (binaryAddressedTest_to_scaledSplitTest f_P f_Q p r F m
    E_P L_P i_P d_P y_P N_P E_Q L_Q i_Q d_Q y_Q N_Q B_P B_Q G m_G h k e S_sc u v_P v_Q z_c g_G g
    hp.wk hrk.wk hiP.wk hbinP.wk hiQ.wk hbinQ.wk (src.wk.impE Prf.hyp0))

/-- 10. Convert `binaryAddressedGramChecks` into `scaledSplitGramChecks`. -/
theorem binaryAddressedGramChecks_to_scaledSplit (a E_I : ZB) (c_sc : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2) (f_P f_Q : PTm 2)
    (r F m E_P L_P i_P d_P y_P N_P E_Q L_Q i_Q d_Q y_Q N_Q B_P B_Q G m_G h k e d_out S_sc N x : PTm n)
    (hrk : Γ ⊢[PRAAx] le r k)
    (hiP : Γ ⊢[PRAAx] lt i_P d_P) (hbinP : Γ ⊢[PRAAx] binaryList L_P (succ e))
    (hiQ : Γ ⊢[PRAAx] lt i_Q d_Q) (hbinQ : Γ ⊢[PRAAx] binaryList L_Q (succ e))
    (src : Γ ⊢[PRAAx] binaryAddressedGramChecks a E_I c_sc u_D v_P v_Q f_aux g_G f_P f_Q
      r F m E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G m_G h k e d_out S_sc N x) :
    Γ ⊢[PRAAx] scaledSplitGramChecks a E_I c_sc u_D v_P v_Q f_aux g_G
      r F m
      (applyRows E_P L_P (inst2 f_P i_P y_P) h k N_P e)
      (applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) h k N_Q e)
      B_P B_Q G m_G h k e d_out S_sc N x := by
  unfold scaledSplitGramChecks
  simp only [Syn.shift, subst_applyRows, subst_inst2]
  ipra_enter [hlt, hp] with [hrk, hiP, hbinP, hiQ, hbinQ]
  have row := (src.allOpen.wk.wk.impE hlt).impE hp
  exact .andI
    (.impI (binaryAddressedProbe_to_scaledSplitProbe f_P f_Q
      (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _
      hp.wk hrk.wk hiP.wk hbinP.wk hiQ.wk hbinQ.wk (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (binaryAddressedProbe_to_scaledSplitProbe f_P f_Q
      (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _
      hp.wk hrk.wk hiP.wk hbinP.wk hiQ.wk hbinQ.wk (row.andE₂.wk.impE Prf.hyp0)))

/-- 11. Combine `RationalGraphColumns.weighted_compressed_change` and `onFrame_quotient`
to certify a quotient-weighted frame product over a compressed polynomial table. -/
theorem onFrame_quotient_of_compressed (p a q F m A B D F_fr h k l r m_out e d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] nonzero a)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m (succ d))
    (hf : Γ ⊢[PRAAx] coefficients p F m) (hkl : Γ ⊢[PRAAx] le k l)
    (outer : Γ ⊢[PRAAx] weightedTail p a (changeTable A B h k r e) h zero r e)
    (inner : Γ ⊢[PRAAx] onFrame p (divide q a) D F_fr r m_out d) :
    Γ ⊢[PRAAx] onFrame p q
      (product (changeTable (compressedTable F m A h l e d) B h k r d) D d h r m_out)
      F_fr h m_out (d + d) :=
  onFrame_quotient hp ha (weighted_compressed_change d hp hm hd hf hkl outer) inner

#print axioms weightedTail_to_fitsTail
#print axioms weightedTail_prefix
#print axioms weightedTail_suffix
#print axioms addressWeight_value
#print axioms binary_applyRows_weightedTail
#print axioms prefix_applyRows_weightedTail
#print axioms binary_applyRows_fitsTail_split
#print axioms binaryAddressedTest_to_scaledSplitTest
#print axioms binaryAddressedProbe_to_scaledSplitProbe
#print axioms binaryAddressedGramChecks_to_scaledSplit
#print axioms onFrame_quotient_of_compressed

end LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates
  (binaryAddressedGramChecks binaryAddressedGramChecks_to_scaledSplit)
open _root_.LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
  (embeddingBlend embeddingLift)
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct
  (rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates
  (monicComparisonChecks monicPlaceBudgetChecks)
open _root_.LeanProofs.IPRA.Analysis.MonicFamilyAndProductRatioScalarCertificates
  (productRatio productRatioScalarChecks)
open _root_.LeanProofs.IPRA.Analysis.PrescribedScalarCertificates (prescribedBelowChecks)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows binaryList)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (embeddedMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain (net)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable (table)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace `left`/`right` with binary-dictionary addressed tables `applyRows` before
applying `withScaledSplitTables`. -/
def withBinaryAddressedTables (a : CorrectedGramData n) (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out : PTm n) : CorrectedGramData n :=
  { a with
    left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P a.entryDegree
    right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q a.entryDegree }.withScaledSplitTables
    B_P B_Q G_aux m_G f_aux x N r d_out

/-- Binary-dictionary addressed Gram certificate on `a`. -/
def binaryAddressedGramChecks (a : CorrectedGramData n) (a_zb E_I : ZB) (c_sc : PTm 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G_aux m_G : PTm n)
    (u_D v_P v_Q f_aux g_G : ZT 2) (r d_out S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.Analysis.BinaryAddressedTableCertificates.binaryAddressedGramChecks
    a_zb E_I c_sc u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
    E_P L_P i_P y_P N_P E_Q L_Q i_Q y_Q N_Q B_P B_Q G_aux m_G
    a.rowCount a.columnCount a.entryDegree d_out S_sc N x

/-- 12. Joint `nonzero` and `signedBounds` for binary-addressed tables with monic-norm place budgets. -/
theorem binaryAddressed_and_monicPlaceBudget_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (B_G_bd B_Z_bd : ZT 2)
    (A_G A'_G C_G C'_G E_G L_G N_G_pl A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z_pl : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hiP : Δ ⊢[PRAAx] lt i_P d_P_fam) (hbinP : Δ ⊢[PRAAx] binaryList L_P (succ a.entryDegree))
    (hiQ : Δ ⊢[PRAAx] lt i_Q d_Q_fam) (hbinQ : Δ ⊢[PRAAx] binaryList L_Q (succ a.entryDegree))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.binaryAddressedGramChecks a_zb (fees I_zb one a.degree) S_sc f_P f_Q
      E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicPlaceBudgetChecks (fees G_zb one a.degree) B_G_bd
      A_G A'_G C_G C'_G E_G L_G N_G_pl F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicPlaceBudgetChecks (fees Z_zb one a.degree) B_Z_bd
      A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z_pl F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicPlaceBudget_and_scaledSplit_settled_at a_zb I_zb G_zb Z_zb
    B_G_bd B_Z_bd A_G A'_G C_G C'_G E_G L_G N_G_pl A_Z A'_Z C_Z C'_Z E_Z L_Z N_Z_pl
    F_G G_G d_G_n F_Z G_Z d_Z_n B_P B_Q G_aux m_G r d_out S_sc N C u_D v_P v_Q f_aux g_G
    hN hm hr hD_rk
    (binaryAddressedGramChecks_to_scaledSplit a_zb (fees I_zb one a.degree) S_sc
      u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
      E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d
      B_P B_Q G_aux m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
      hr hiP hbinP hiQ hbinQ hD_chk)
    hqG_nz hqZ_nz hG_chk hZ_chk

/-- 13. Joint `nonzero` and `signedBounds` for binary-addressed tables with monic-norm comparisons. -/
theorem binaryAddressed_and_monicComparison_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (B_G_cmp B_Z_cmp : PTm 2)
    (F_G G_G d_G_n F_Z G_Z d_Z_n : PTm 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hiP : Δ ⊢[PRAAx] lt i_P d_P_fam) (hbinP : Δ ⊢[PRAAx] binaryList L_P (succ a.entryDegree))
    (hiQ : Δ ⊢[PRAAx] lt i_Q d_Q_fam) (hbinQ : Δ ⊢[PRAAx] binaryList L_Q (succ a.entryDegree))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.binaryAddressedGramChecks a_zb (fees I_zb one a.degree) S_sc f_P f_Q
      E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hqG_nz : Δ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hG_chk : Δ ⊢[PRAAx] monicComparisonChecks (fees G_zb one a.degree) B_G_cmp F_G G_G S_sc d_G_n N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] monicComparisonChecks (fees Z_zb one a.degree) B_Z_cmp F_Z G_Z S_sc d_Z_n N (var 0)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicComparison_and_scaledSplit_settled_at a_zb I_zb G_zb Z_zb
    B_G_cmp B_Z_cmp F_G G_G d_G_n F_Z G_Z d_Z_n B_P B_Q G_aux m_G r d_out S_sc N C u_D v_P v_Q f_aux g_G
    hN hm hr hD_rk
    (binaryAddressedGramChecks_to_scaledSplit a_zb (fees I_zb one a.degree) S_sc
      u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
      E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d
      B_P B_Q G_aux m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
      hr hiP hbinP hiQ hbinQ hD_chk)
    hqG_nz hqZ_nz hG_chk hZ_chk

/-- 14. Joint `nonzero` and `signedBounds` for binary-addressed tables with product-ratio scalars. -/
theorem binaryAddressed_and_productRatio_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb R_G R_Z : ZB)
    (f_G_pr g_G_pr h_G f_Z_pr g_Z_pr h_Z : PTm 2)
    (a_G b_G N_G x_G y_G u_G z_G a_Z b_Z N_Z x_Z y_Z u_Z z_Z : PTm 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hiP : Δ ⊢[PRAAx] lt i_P d_P_fam) (hbinP : Δ ⊢[PRAAx] binaryList L_P (succ a.entryDegree))
    (hiQ : Δ ⊢[PRAAx] lt i_Q d_Q_fam) (hbinQ : Δ ⊢[PRAAx] binaryList L_Q (succ a.entryDegree))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.binaryAddressedGramChecks a_zb (fees I_zb one a.degree) S_sc f_P f_Q
      E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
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
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withProductRatioScalars h_G h_Z a_G b_G N_G u_G a_Z b_Z N_Z u_Z
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.productRatio_and_scaledSplit_settled_at a_zb I_zb G_zb Z_zb R_G R_Z
    f_G_pr g_G_pr h_G f_Z_pr g_Z_pr h_Z
    a_G b_G N_G x_G y_G u_G z_G a_Z b_Z N_Z x_Z y_Z u_Z z_Z
    B_P B_Q G_aux m_G r d_out S_sc N C u_D v_P v_Q f_aux g_G
    hN hm hr hD_rk
    (binaryAddressedGramChecks_to_scaledSplit a_zb (fees I_zb one a.degree) S_sc
      u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
      E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d
      B_P B_Q G_aux m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
      hr hiP hbinP hiQ hbinQ hD_chk)
    haG hbG eaG ebG hhG hG_chk haZ hbZ eaZ ebZ hhZ hZ_chk

/-- 15. Joint `nonzero` and `signedBounds` for binary-addressed tables with prescribed scalars. -/
theorem binaryAddressed_and_prescribedScalars_settled_at {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (a_zb I_zb G_zb Z_zb : ZB) (f_G f_Z : ZT 2)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d : PTm 1)
    (B_P B_Q G_aux m_G r d_out S_sc N C : PTm 1)
    (u_D v_P v_Q f_aux g_G : ZT 2)
    (hN : Δ ⊢[PRAAx] le N C) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hr : Δ ⊢[PRAAx] le r a.columnCount)
    (hiP : Δ ⊢[PRAAx] lt i_P d_P_fam) (hbinP : Δ ⊢[PRAAx] binaryList L_P (succ a.entryDegree))
    (hiQ : Δ ⊢[PRAAx] lt i_Q d_Q_fam) (hbinQ : Δ ⊢[PRAAx] binaryList L_Q (succ a.entryDegree))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out).D)
    (hD_chk : Δ ⊢[PRAAx] a.binaryAddressedGramChecks a_zb (fees I_zb one a.degree) S_sc f_P f_Q
      E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G u_D v_P v_Q f_aux g_G r d_out S_sc N (var 0))
    (hG_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees G_zb one a.degree) f_G S_sc N (var 0))
    (hZ_chk : Δ ⊢[PRAAx] prescribedBelowChecks (fees Z_zb one a.degree) f_Z S_sc N (var 0)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux (var 0) N r d_out
    let E_blend := fees (embeddingBlend I_zb G_zb Z_zb (embeddingLift (fm.auxiliary r))) one fm.degree
    let fc := fm.withPrescribedScalars f_G f_Z (var 0) N
    Δ ⊢[PRAAx] nonzero (fc.q r) ⋏
      signedBounds (table (net a_zb E_blend S_sc) N C (var 0)) C (fc.q r) S_sc fm.degree := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.scaledSplit_and_prescribedScalars_settled_at a_zb I_zb G_zb Z_zb
    f_G f_Z f_aux g_G B_P B_Q G_aux m_G r d_out S_sc N C u_D v_P v_Q
    hN hm hr hD_rk
    (binaryAddressedGramChecks_to_scaledSplit a_zb (fees I_zb one a.degree) S_sc
      u_D v_P v_Q f_aux g_G f_P f_Q r a.modulus a.degree
      E_P L_P i_P d_P_fam y_P N_P_d E_Q L_Q i_Q d_Q_fam y_Q N_Q_d
      B_P B_Q G_aux m_G a.rowCount a.columnCount a.entryDegree d_out S_sc N (var 0)
      hr hiP hbinP hiQ hbinQ hD_chk)
    hG_chk hZ_chk

/-- 16. All three factor `norms` for binary-addressed tables with monic-norm scalars from root products. -/
theorem binaryAddressed_monicNorm_norms_of_rootProducts (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z : PTm n)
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
    (haG : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_G G_G d_G_n) d_G_n
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen K_G)
    (haZ : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_Z G_Z d_Z_n) d_Z_n
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen K_Z) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicNormScaledSplit_norms_of_rootProducts B_P B_Q G_aux m_G f_aux x N r d_out D
    F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD hdG hdZ sep tests haG haZ

/-- 17. Logarithmic bound for binary-addressed tables with monic-norm scalars from root products. -/
theorem binaryAddressed_monicNorm_log_of_rootProducts (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out P D : PTm n)
    (F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z : PTm n)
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
    (hqG_nz : Γ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Γ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hD_rk : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).D)
    (haG : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_G G_G d_G_n) d_G_n
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen K_G)
    (haZ : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F_Z G_Z d_Z_n) d_Z_n
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen K_Z) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] logBound ((fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicNormScaledSplit_log_of_rootProducts B_P B_Q G_aux m_G f_aux x N r d_out P D
    F_G G_G d_G_n K_G F_Z G_Z d_Z_n K_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD hdG hdZ sep tests hqG_nz hqZ_nz hD_rk haG haZ

#print axioms binaryAddressed_and_monicPlaceBudget_settled_at
#print axioms binaryAddressed_and_monicComparison_settled_at
#print axioms binaryAddressed_and_productRatio_settled_at
#print axioms binaryAddressed_and_prescribedScalars_settled_at
#print axioms binaryAddressed_monicNorm_norms_of_rootProducts
#print axioms binaryAddressed_monicNorm_log_of_rootProducts

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
