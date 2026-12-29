import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ComputedRadiusAndBasisIndexCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientEmbeddingCap
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerFactorEmbeddingCap
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFlatNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionPlace
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedGramPrice
import IPRADerivations.Foundations.ExactEmbeddingCapBudgets

/-! # Exact root-of-unity embedding caps, flat/convolution transfer, and weighted Gram price certificates

Zero-`GRH` module at arbitrary arity `n` extending
`ComputedRadiusAndBasisIndexCertificates` with:
1. Exact root-of-unity embedding caps (`norm_bounded_of_exact_samples`,
   `norm_bounded_of_power_factor`, `norm_bounded_of_zero_remainder`,
   `norm_cross_bound_of_zero_remainder`) via
   `RationalMonicExactEmbeddingCap`, `RationalMonicPowerFactorEmbeddingCap`,
   and `RationalMonicQuotientEmbeddingCap`.
2. Flat-coefficient norm transfer (`flat_norm_bounded_transfer`,
   `flat_norm_val_transfer`) via `RationalMonicRepresentation.flat_norm`.
3. Convolution product-remainder valuation upper bounds
   (`convolution_remainder_bound`) via
   `RationalMonicConvolutionPlace.remainder_valuation`.
4. Weighted Gram price and local prime probe certificates
   (`weightedGramPriceRow`, `weightedGramPriceChecks`,
   `weightedGramPrice_to_bound`, `weightedGramPriceRow_to_scalarValRow`,
   `weightedGramPriceChecks_to_scalarValChecks`, `localPrimeProbe_to_bound`)
   via `RationalWeightedGramPrice` and `TerminalLocalPrime`.

Structured into two namespaces matching Waves 25–50:
1. `LeanProofs.IPRA.Analysis.ExactEmbeddingCapAndWeightedGramCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.ExactEmbeddingCapAndWeightedGramCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation (bezoutIdentity)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicNorm (input)
open _root_.LeanProofs.IPRA.Analysis.GaussianPowerFactorBezout (leftWitness rightWitness)
open _root_.LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (cofactor zeroRemainder)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct (product)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open _root_.LeanProofs.IPRA.Analysis.MonicNormPlaceAndRootProductCertificates
  (norm_bounded_of_rootProductBounds)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cross_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_embed_iff embed embed_eq_iff)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicAction (flat)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConvolutionPlace (remainder_valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (cofinalValueCaps polynomial root_product_bound_of_exact_samples)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerFactorEmbeddingCap
  (root_product_bound_of_power_factor)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicQuotientEmbeddingCap
  (root_product_bound_of_zero_remainder)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicRepresentation (flat_norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicSplitProduct (productRemainder)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (congr_value nonzero subst_nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Analysis.WeightedGramAndConstantScalarCertificates
  (scalarValChecks scalarValRow)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrime
  (probe rational subst_rational)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.ComputedRadiusAndBasisIndexBudgets
  (zle_neg_mul_of_mul_le_and_le zle_neg_mul_zero_of_mul_le)
open _root_.LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le zle_neg_mul_of_add_upper_bounds)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.MonicNormPlaceBudgets (zle_neg_mul_of_eq_and_le)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Definitions: weighted Gram price local certificate checks
-- ============================================================================

/-- Pointwise weighted Gram price test row for `rational F m P Q h k d`. -/
def weightedGramPriceRow (E_X : ZB) (u_shift e_bd : ZT 2)
    (p r F m P Q h k d S_sc N x : PTm n) : Fm PTm n :=
  _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice.test
    p r F m P Q h k d S_sc (u_shift.subst ![p, x]) (e_bd.subst ![p, x]) ⋏
  (lt p N ⟶ zle (ZT.ofNat m * e_bd.subst ![p, x]) (E_X.val p x)) ⋏
  (le N p ⟶ zle (ZT.ofNat m * e_bd.subst ![p, x]) (ZT.ofNat zero))

/-- Global prime-bounded check certifying `scalarValChecks E_X (rational F m P Q h k d) S_sc N x`
via `RationalWeightedGramPrice.test`. -/
def weightedGramPriceChecks (E_X : ZB) (u_shift e_bd : ZT 2)
    (r F m P Q h k d S_sc N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N + succ (denominatorOf
      (rational (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
        (Syn.shift h) (Syn.shift k) (Syn.shift d)))) ⟶
    prime (var 0) ⟶
    weightedGramPriceRow E_X u_shift e_bd (var 0)
      (Syn.shift r) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
      (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift S_sc) (Syn.shift N) (Syn.shift x))

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Lift an exact-sample root-product bound for `norm F G m` to any rational cap `U_tgt / V_tgt`. -/
theorem norm_bounded_of_exact_samples (F G P Q m U V K U_tgt V_tgt : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial F m) P Q)
    (caps : Γ ⊢[PRAAx] cofinalValueCaps F G P Q m U V K)
    (hVt : Γ ⊢[PRAAx] le one V_tgt)
    (hcross : Γ ⊢[PRAAx] le (pw U m * V_tgt) (U_tgt * pw V m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) U_tgt V_tgt := by
  have hVm : Γ ⊢[PRAAx] le one (pw V m) := pw_one_le hV m
  have hb := norm_bounded_of_rootProductBounds F G m (pw U m) (pw V m) one h.andE₁ hVm
    (root_product_bound_of_exact_samples F G P Q m U V K h hV bezout caps)
  have h1 := (bounded_embed_iff (norm F G m) (pw U m) hVm).iffMp hb
  exact (bounded_embed_iff (norm F G m) U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le (zabs (numeratorOf (norm F G m)))
      (pw U m) (pw V m) U_tgt V_tgt (denominatorOf (norm F G m)) hVm h1 hcross)

/-- 2. Lift a root-of-unity factorization embedding cap for `norm F G m` to `U_tgt / V_tgt`. -/
theorem norm_bounded_of_power_factor (F G H m M k U V K U_tgt V_tgt : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (factorization : Γ ⊢[PRAAx] product (polynomial F m) H m M ≐
      GaussianRationalPowerMinusOne.polynomial (succ k))
    (caps : Γ ⊢[PRAAx] cofinalValueCaps F G (leftWitness H M k) (rightWitness H k) m U V K)
    (hVt : Γ ⊢[PRAAx] le one V_tgt)
    (hcross : Γ ⊢[PRAAx] le (pw U m * V_tgt) (U_tgt * pw V m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) U_tgt V_tgt := by
  have hVm : Γ ⊢[PRAAx] le one (pw V m) := pw_one_le hV m
  have hb := norm_bounded_of_rootProductBounds F G m (pw U m) (pw V m) one h.andE₁ hVm
    (root_product_bound_of_power_factor F G H m M k U V K h hV hH factorization caps)
  have h1 := (bounded_embed_iff (norm F G m) (pw U m) hVm).iffMp hb
  exact (bounded_embed_iff (norm F G m) U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le (zabs (numeratorOf (norm F G m)))
      (pw U m) (pw V m) U_tgt V_tgt (denominatorOf (norm F G m)) hVm h1 hcross)

/-- 3. Lift a zero-remainder root-of-unity quotient cap for `norm F G m` to `U_tgt / V_tgt`. -/
theorem norm_bounded_of_zero_remainder (F G m k U V K U_tgt V_tgt : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (hZero : Γ ⊢[PRAAx] zeroRemainder (polynomial F m) m k)
    (caps : let H := cofactor (polynomial F m) m k
      Γ ⊢[PRAAx] cofinalValueCaps F G (leftWitness H (succ (succ k)) k) (rightWitness H k) m U V K)
    (hVt : Γ ⊢[PRAAx] le one V_tgt)
    (hcross : Γ ⊢[PRAAx] le (pw U m * V_tgt) (U_tgt * pw V m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) U_tgt V_tgt := by
  have hVm : Γ ⊢[PRAAx] le one (pw V m) := pw_one_le hV m
  have hb := norm_bounded_of_rootProductBounds F G m (pw U m) (pw V m) one h.andE₁ hVm
    (root_product_bound_of_zero_remainder F G m k U V K h hV hZero caps)
  have h1 := (bounded_embed_iff (norm F G m) (pw U m) hVm).iffMp hb
  exact (bounded_embed_iff (norm F G m) U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le (zabs (numeratorOf (norm F G m)))
      (pw U m) (pw V m) U_tgt V_tgt (denominatorOf (norm F G m)) hVm h1 hcross)

/-- 4. Cleared cross-multiplication test for `norm F G m` from a zero-remainder root-of-unity cap. -/
theorem norm_cross_bound_of_zero_remainder (F G m k U V K bot top : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (hZero : Γ ⊢[PRAAx] zeroRemainder (polynomial F m) m k)
    (caps : let H := cofactor (polynomial F m) m k
      Γ ⊢[PRAAx] cofinalValueCaps F G (leftWitness H (succ (succ k)) k) (rightWitness H k) m U V K)
    (hcross : Γ ⊢[PRAAx] le (pw U m * bot) (top * pw V m)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf (norm F G m)) * bot) (top * denominatorOf (norm F G m)) := by
  have hVm : Γ ⊢[PRAAx] le one (pw V m) := pw_one_le hV m
  have hb := norm_bounded_of_rootProductBounds F G m (pw U m) (pw V m) one h.andE₁ hVm
    (root_product_bound_of_zero_remainder F G m k U V K h hV hZero caps)
  exact cross_bound (norm F G m) (pw U m) (pw V m) bot top hVm hb hcross

/-- 5. Transfer an archimedean bound from the flat coefficient norm back to `norm F G m`. -/
theorem flat_norm_bounded_transfer (F G m U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hb : Γ ⊢[PRAAx] bounded (embed (norm F (rows (flat G m) m) m)) U V) :
    Γ ⊢[PRAAx] bounded (embed (norm F G m)) U V :=
  bound_congr (flat_norm F G m hm hf hg) (.eqRefl _) (.eqRefl _) hb

/-- 6. Transfer nonvanishing and a scaled valuation bound from the flat coefficient norm to `norm F G m`. -/
theorem flat_norm_val_transfer (p F G m S_sc : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hn_flat : Γ ⊢[PRAAx] nonzero (norm F (rows (flat G m) m) m))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F (rows (flat G m) m) m))) B) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ zle (-(ZT.ofNat S_sc * value p (norm F G m))) B := by
  have eq := (embed_eq_iff _ _).iffMp (flat_norm F G m hm hf hg).eqSymm
  have cv := congr_value p (norm F G m) (norm F (rows (flat G m) m) m) hp hn_flat eq
  exact .andI cv.andE₁ (zle_neg_mul_of_eq_and_le S_sc _ _ B cv.andE₂ hB)

/-- 7. Nonvanishing and scaled valuation upper bound for a computed monic convolution remainder. -/
theorem convolution_remainder_bound (F G H m p S_sc : PTm n) (B1 B2 B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hLen : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hH : Γ ⊢[PRAAx] rowShape H m zero)
    (nG : Γ ⊢[PRAAx] nonzero (norm F G m)) (nH : Γ ⊢[PRAAx] nonzero (norm F H m))
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F G m))) B1)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (norm F H m))) B2)
    (hB : Γ ⊢[PRAAx] zle (B1 + B2) B) :
    Γ ⊢[PRAAx] nonzero (norm F (productRemainder F G H m) m) ⋏
      zle (-(ZT.ofNat S_sc * value p (norm F (productRemainder F G H m) m))) B := by
  have rv := remainder_valuation F G H m p hp hm hLen hF hG hH nG nH
  exact .andI rv.andE₁
    (zle_neg_mul_of_add_upper_bounds S_sc _ _ _ B1 B2 B rv.andE₂ h1 h2 hB)

/-- 8. Derive a scaled valuation upper bound on `rational F m P Q h k d` from `RationalWeightedGramPrice.test`. -/
theorem weightedGramPrice_to_bound (p r F m P Q h k d S_sc : PTm n) (u e B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (ht : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice.test
      p r F m P Q h k d S_sc u e)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (rational F m P Q h k d))) B :=
  zle_neg_mul_of_mul_le_and_le S_sc m _ e B
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice.bound
      p r F m P Q h k d S_sc u e hp hm hr hn ht) hB

/-- 9. Convert `weightedGramPriceRow` into `scalarValRow E_X p (rational F m P Q h k d) S_sc N x`. -/
theorem weightedGramPriceRow_to_scalarValRow (E_X : ZB) (u_shift e_bd : ZT 2)
    (p r F m P Q h k d S_sc N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (row : Γ ⊢[PRAAx] weightedGramPriceRow E_X u_shift e_bd p r F m P Q h k d S_sc N x) :
    Γ ⊢[PRAAx] scalarValRow E_X p (rational F m P Q h k d) S_sc N x := by
  have ht := row.andE₁
  have hlt := row.andE₂.andE₁
  have hge := row.andE₂.andE₂
  exact .andI
    (.impI (weightedGramPrice_to_bound p r F m P Q h k d S_sc
      (u_shift.subst ![p, x]) (e_bd.subst ![p, x]) (E_X.val p x)
      hp.wk hm.wk hr.wk hn.wk ht.wk (hlt.wk.impE Prf.hyp0)))
    (.impI (zle_neg_mul_zero_of_mul_le S_sc m _ (e_bd.subst ![p, x])
      (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPrice.bound
        p r F m P Q h k d S_sc (u_shift.subst ![p, x]) (e_bd.subst ![p, x])
        hp.wk hm.wk hr.wk hn.wk ht.wk)
      (hge.wk.impE Prf.hyp0)))

/-- 10. Convert `weightedGramPriceChecks` into `scalarValChecks E_X (rational F m P Q h k d) S_sc N x`. -/
theorem weightedGramPriceChecks_to_scalarValChecks (E_X : ZB) (u_shift e_bd : ZT 2)
    (r F m P Q h k d S_sc N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (src : Γ ⊢[PRAAx] weightedGramPriceChecks E_X u_shift e_bd r F m P Q h k d S_sc N x) :
    Γ ⊢[PRAAx] scalarValChecks E_X (rational F m P Q h k d) S_sc N x := by
  unfold scalarValChecks
  rw [show Syn.shift (rational F m P Q h k d) =
      rational (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
        (Syn.shift h) (Syn.shift k) (Syn.shift d) by
    simp only [Syn.shift, subst_rational]]
  ipra_enter [hlt, hp] with [hm, hr, hn] using [subst_nonzero, subst_rational]
  exact weightedGramPriceRow_to_scalarValRow E_X u_shift e_bd (var 0)
    (Syn.shift r) (Syn.shift F) (Syn.shift m) (Syn.shift P) (Syn.shift Q)
    (Syn.shift h) (Syn.shift k) (Syn.shift d) (Syn.shift S_sc) (Syn.shift N) (Syn.shift x)
    hp hm hr hn ((src.allOpen.wk.wk.impE hlt).impE hp)

/-- 11. Derive a scaled valuation upper bound on `rational F m P Q h k d` from `TerminalLocalPrime.probe`. -/
theorem localPrimeProbe_to_bound (p F m P Q h k d S_sc v_loss : PTm n) (e B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (ht : Γ ⊢[PRAAx] probe p F m P Q h k d S_sc v_loss e)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * value p (rational F m P Q h k d))) B :=
  zle_neg_mul_of_mul_le_and_le S_sc m _ e B
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrime.bound
      p F m P Q h k d S_sc v_loss e hp hm hn ht) hB

#print axioms norm_bounded_of_exact_samples
#print axioms norm_bounded_of_power_factor
#print axioms norm_bounded_of_zero_remainder
#print axioms norm_cross_bound_of_zero_remainder
#print axioms flat_norm_bounded_transfer
#print axioms flat_norm_val_transfer
#print axioms convolution_remainder_bound
#print axioms weightedGramPrice_to_bound
#print axioms weightedGramPriceRow_to_scalarValRow
#print axioms weightedGramPriceChecks_to_scalarValChecks
#print axioms localPrimeProbe_to_bound

end LeanProofs.IPRA.Analysis.ExactEmbeddingCapAndWeightedGramCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.ExactEmbeddingCapAndWeightedGramCertificates
  (norm_bounded_of_exact_samples norm_bounded_of_power_factor norm_bounded_of_zero_remainder)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation (bezoutIdentity)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicNorm (input)
open _root_.LeanProofs.IPRA.Analysis.GaussianPowerFactorBezout (leftWitness rightWitness)
open _root_.LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (cofactor zeroRemainder)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct (product)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap (cofinalValueCaps polynomial)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withMonicNormScalars` from zero-remainder root-of-unity embedding caps. -/
theorem direct_monicNorm_norms_of_zeroRemainder (a : CorrectedGramData n)
    (r D F_G G_G d_G_n k_G U_G V_G K_G F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hinG : Γ ⊢[PRAAx] input F_G G_G d_G_n zero zero) (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hzeroG : Γ ⊢[PRAAx] zeroRemainder (polynomial F_G d_G_n) d_G_n k_G)
    (hcapsG : let H := cofactor (polynomial F_G d_G_n) d_G_n k_G
      Γ ⊢[PRAAx] cofinalValueCaps F_G G_G (leftWitness H (succ (succ k_G)) k_G)
        (rightWitness H k_G) d_G_n U_G V_G K_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hinZ : Γ ⊢[PRAAx] input F_Z G_Z d_Z_n zero zero) (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hzeroZ : Γ ⊢[PRAAx] zeroRemainder (polynomial F_Z d_Z_n) d_Z_n k_Z)
    (hcapsZ : let H := cofactor (polynomial F_Z d_Z_n) d_Z_n k_Z
      Γ ⊢[PRAAx] cofinalValueCaps F_Z G_Z (leftWitness H (succ (succ k_Z)) k_Z)
        (rightWitness H k_Z) d_Z_n U_Z V_Z K_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_bounded_of_zero_remainder F_G G_G d_G_n k_G U_G V_G K_G _ _ hinG hVG_in hzeroG hcapsG hVG hcrossG)
    (norm_bounded_of_zero_remainder F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z _ _ hinZ hVZ_in hzeroZ hcapsZ hVZ hcrossZ)

/-- 13. Direct logarithmic bound on `a.withMonicNormScalars` from zero-remainder root-of-unity embedding caps. -/
theorem direct_monicNorm_log_of_zeroRemainder (a : CorrectedGramData n)
    (r P D F_G G_G d_G_n k_G U_G V_G K_G F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Γ ⊢[PRAAx] nonzero (norm F_G G_G d_G_n))
    (hqZ_nz : Γ ⊢[PRAAx] nonzero (norm F_Z G_Z d_Z_n))
    (hD_rk : Γ ⊢[PRAAx] a.fullRankOf a.D)
    (hinG : Γ ⊢[PRAAx] input F_G G_G d_G_n zero zero) (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hzeroG : Γ ⊢[PRAAx] zeroRemainder (polynomial F_G d_G_n) d_G_n k_G)
    (hcapsG : let H := cofactor (polynomial F_G d_G_n) d_G_n k_G
      Γ ⊢[PRAAx] cofinalValueCaps F_G G_G (leftWitness H (succ (succ k_G)) k_G)
        (rightWitness H k_G) d_G_n U_G V_G K_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hinZ : Γ ⊢[PRAAx] input F_Z G_Z d_Z_n zero zero) (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hzeroZ : Γ ⊢[PRAAx] zeroRemainder (polynomial F_Z d_Z_n) d_Z_n k_Z)
    (hcapsZ : let H := cofactor (polynomial F_Z d_Z_n) d_Z_n k_Z
      Γ ⊢[PRAAx] cofinalValueCaps F_Z G_Z (leftWitness H (succ (succ k_Z)) k_Z)
        (rightWitness H k_Z) d_Z_n U_Z V_Z K_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    Γ ⊢[PRAAx] logBound ((a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hqG_nz hqZ_nz hD_rk
    (norm_bounded_of_zero_remainder F_G G_G d_G_n k_G U_G V_G K_G _ _ hinG hVG_in hzeroG hcapsG hVG hcrossG)
    (norm_bounded_of_zero_remainder F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z _ _ hinZ hVZ_in hzeroZ hcapsZ hVZ hcrossZ)

/-- 14. Direct `norms` on `a.withMonicNormScalars` from root-of-unity factorization embedding caps. -/
theorem direct_monicNorm_norms_of_powerFactor (a : CorrectedGramData n)
    (r D F_G G_G H_G d_G_n M_G k_G U_G V_G K_G F_Z G_Z H_Z d_Z_n M_Z k_Z U_Z V_Z K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hinG : Γ ⊢[PRAAx] input F_G G_G d_G_n zero zero) (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hHG : Γ ⊢[PRAAx] length H_G ≐ succ M_G)
    (hfacG : Γ ⊢[PRAAx] product (polynomial F_G d_G_n) H_G d_G_n M_G ≐
      GaussianRationalPowerMinusOne.polynomial (succ k_G))
    (hcapsG : Γ ⊢[PRAAx] cofinalValueCaps F_G G_G (leftWitness H_G M_G k_G)
      (rightWitness H_G k_G) d_G_n U_G V_G K_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hinZ : Γ ⊢[PRAAx] input F_Z G_Z d_Z_n zero zero) (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hHZ : Γ ⊢[PRAAx] length H_Z ≐ succ M_Z)
    (hfacZ : Γ ⊢[PRAAx] product (polynomial F_Z d_Z_n) H_Z d_Z_n M_Z ≐
      GaussianRationalPowerMinusOne.polynomial (succ k_Z))
    (hcapsZ : Γ ⊢[PRAAx] cofinalValueCaps F_Z G_Z (leftWitness H_Z M_Z k_Z)
      (rightWitness H_Z k_Z) d_Z_n U_Z V_Z K_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_bounded_of_power_factor F_G G_G H_G d_G_n M_G k_G U_G V_G K_G _ _
      hinG hVG_in hHG hfacG hcapsG hVG hcrossG)
    (norm_bounded_of_power_factor F_Z G_Z H_Z d_Z_n M_Z k_Z U_Z V_Z K_Z _ _
      hinZ hVZ_in hHZ hfacZ hcapsZ hVZ hcrossZ)

/-- 15. Direct `norms` on `a.withMonicNormScalars` from exact-sample Bézout caps. -/
theorem direct_monicNorm_norms_of_exactSamples (a : CorrectedGramData n)
    (r D F_G G_G P_G Q_G d_G_n U_G V_G K_G F_Z G_Z P_Z Q_Z d_Z_n U_Z V_Z K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (tests : Γ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hinG : Γ ⊢[PRAAx] input F_G G_G d_G_n zero zero) (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hbezG : Γ ⊢[PRAAx] bezoutIdentity (polynomial F_G d_G_n) P_G Q_G)
    (hcapsG : Γ ⊢[PRAAx] cofinalValueCaps F_G G_G P_G Q_G d_G_n U_G V_G K_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G d_G_n))
    (hinZ : Γ ⊢[PRAAx] input F_Z G_Z d_Z_n zero zero) (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hbezZ : Γ ⊢[PRAAx] bezoutIdentity (polynomial F_Z d_Z_n) P_Z Q_Z)
    (hcapsZ : Γ ⊢[PRAAx] cofinalValueCaps F_Z G_Z P_Z Q_Z d_Z_n U_Z V_Z K_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    Γ ⊢[PRAAx] (a.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Γ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (norm F_G G_G d_G_n) (norm F_Z G_Z d_Z_n)
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (norm_bounded_of_exact_samples F_G G_G P_G Q_G d_G_n U_G V_G K_G _ _
      hinG hVG_in hbezG hcapsG hVG hcrossG)
    (norm_bounded_of_exact_samples F_Z G_Z P_Z Q_Z d_Z_n U_Z V_Z K_Z _ _
      hinZ hVZ_in hbezZ hcapsZ hVZ hcrossZ)

/-- 16. All three factor `norms` for scaled split-buffer tables with monic-norm scalars
from zero-remainder root-of-unity embedding caps. -/
theorem monicNormScaledSplit_norms_of_zeroRemainder (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G G_G d_G_n k_G U_G V_G K_G F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hinG : Γ ⊢[PRAAx] input F_G G_G d_G_n zero zero) (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hzeroG : Γ ⊢[PRAAx] zeroRemainder (polynomial F_G d_G_n) d_G_n k_G)
    (hcapsG : let H := cofactor (polynomial F_G d_G_n) d_G_n k_G
      Γ ⊢[PRAAx] cofinalValueCaps F_G G_G (leftWitness H (succ (succ k_G)) k_G)
        (rightWitness H k_G) d_G_n U_G V_G K_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum *
        pw V_G d_G_n))
    (hinZ : Γ ⊢[PRAAx] input F_Z G_Z d_Z_n zero zero) (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hzeroZ : Γ ⊢[PRAAx] zeroRemainder (polynomial F_Z d_Z_n) d_Z_n k_Z)
    (hcapsZ : let H := cofactor (polynomial F_Z d_Z_n) d_Z_n k_Z
      Γ ⊢[PRAAx] cofinalValueCaps F_Z G_Z (leftWitness H (succ (succ k_Z)) k_Z)
        (rightWitness H k_Z) d_Z_n U_Z V_Z K_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum *
        pw V_Z d_Z_n)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).direct_monicNorm_norms_of_zeroRemainder
    r D F_G G_G d_G_n k_G U_G V_G K_G F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z
    b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hinG hVG_in hzeroG hcapsG hcrossG hinZ hVZ_in hzeroZ hcapsZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables with monic-norm scalars
from zero-remainder root-of-unity embedding caps. -/
theorem monicNormBinaryAddressed_norms_of_zeroRemainder (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r d_out D : PTm n)
    (F_G G_G d_G_n k_G U_G V_G K_G F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hh : Γ ⊢[PRAAx] le one a.rowCount)
    (hr : Γ ⊢[PRAAx] le r a.columnCount) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Γ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (hinG : Γ ⊢[PRAAx] input F_G G_G d_G_n zero zero) (hVG_in : Γ ⊢[PRAAx] le one V_G)
    (hzeroG : Γ ⊢[PRAAx] zeroRemainder (polynomial F_G d_G_n) d_G_n k_G)
    (hcapsG : let H := cofactor (polynomial F_G d_G_n) d_G_n k_G
      Γ ⊢[PRAAx] cofinalValueCaps F_G G_G (leftWitness H (succ (succ k_G)) k_G)
        (rightWitness H k_G) d_G_n U_G V_G K_G)
    (hcrossG : Γ ⊢[PRAAx] le (pw U_G d_G_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum * pw V_G d_G_n))
    (hinZ : Γ ⊢[PRAAx] input F_Z G_Z d_Z_n zero zero) (hVZ_in : Γ ⊢[PRAAx] le one V_Z)
    (hzeroZ : Γ ⊢[PRAAx] zeroRemainder (polynomial F_Z d_Z_n) d_Z_n k_Z)
    (hcapsZ : let H := cofactor (polynomial F_Z d_Z_n) d_Z_n k_Z
      Γ ⊢[PRAAx] cofinalValueCaps F_Z G_Z (leftWitness H (succ (succ k_Z)) k_Z)
        (rightWitness H k_Z) d_Z_n U_Z V_Z K_Z)
    (hcrossZ : Γ ⊢[PRAAx] le (pw U_Z d_Z_n *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum * pw V_Z d_Z_n)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out
    Γ ⊢[PRAAx] (fm.withMonicNormScalars F_G G_G d_G_n F_Z G_Z d_Z_n).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.monicNormScaledSplit_norms_of_zeroRemainder B_P B_Q G_aux m_G f_aux x N r d_out D
    F_G G_G d_G_n k_G U_G V_G K_G F_Z G_Z d_Z_n k_Z U_Z V_Z K_Z
    b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hinG hVG_in hzeroG hcapsG hcrossG hinZ hVZ_in hzeroZ hcapsZ hcrossZ

#print axioms direct_monicNorm_norms_of_zeroRemainder
#print axioms direct_monicNorm_log_of_zeroRemainder
#print axioms direct_monicNorm_norms_of_powerFactor
#print axioms direct_monicNorm_norms_of_exactSamples
#print axioms monicNormScaledSplit_norms_of_zeroRemainder
#print axioms monicNormBinaryAddressed_norms_of_zeroRemainder

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
