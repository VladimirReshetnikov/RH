import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicCapAndDualRecoveryCertificates
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicRootTable
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFinitePartLog
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyNonzero
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSeparation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicTorsion
import IPRADerivations.Foundations.AutoDyadicRootAndFinitePartBudgets

/-! # Automatic dyadic-root product, finite-part log shift, and separating-domain certificates

Zero-`GRH` module extending `DyadicCapAndDualRecoveryCertificates` with:
1. Automatic dyadic-root product bounds (`auto_dyadic_root_product_bounded_of_power`,
   `auto_dyadic_root_product_bounded_of_scalar`, `auto_dyadic_root_product_cross_bound`)
   via `RationalProductNormalization.root_ratios`.
2. Harmonic root-price upper bounds and weighted finite-part logarithm shifts
   (`harmonic_root_price_upper`, `finite_part_logPrice_upper`,
   `finite_part_logPrice_lower_back`) via `RationalHarmonicRootTable` and
   `RationalFinitePartLog`.
3. Separating-root domain, nonvanishing, torsion period, and fixed-point-free
   certificates (`nonzero_norm_of_separating`, `regular_of_separating_live`,
   `nonzero_comparison_of_separating`, `free_of_separating_nontrivial`,
   `period_and_free_of_separating`) via `RationalMonicSeparation`,
   `RationalMonicFamilyNonzero`, and `RationalMonicTorsion`.

Structured into two namespaces matching Waves 25–53:
1. `LeanProofs.IPRA.Analysis.AutoDyadicRootAndFinitePartCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.AutoDyadicRootAndFinitePartCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate qzero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (bound_congr bounded_power bounded_product_one_left)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (difference)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding
  (reciprocal_bound scalar scalar_nonzero subst_scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cross_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalFinitePart
  (adjustment logPrice part weighted_change)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_embed_iff embed embed_equal embed_multiply scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (harmonicPrices root_prices_of_cap under)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat matEq)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
  (free_of_residue isOne nontrivial_of_entry period_of_residue)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicDomain
  (domain_of_separating separating)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap (polynomial)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
  (arg comparison liveFactors nonzero_comparison nonzero_norm norms
   regular_of_live shapes)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicIteration (iterate)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductNormalization
  (reciprocalCaps rootB rootT root_ratios scaled_product_bound scaled_product_recover)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power power_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.AutoDyadicRootAndFinitePartBudgets
  (zle_add_of_sub_le_right zle_mul_sub_of_le_add_shift
   zle_of_lower_sub_le zle_root_price_of_cap_le)
open _root_.LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Automatically normalize a nonzero rational product via `root_ratios`
and bound it from a bound on `power (product (scalar (rootT f e) (rootB f e)) N (var 0)) e`. -/
theorem auto_dyadic_root_product_bounded_of_power {Δ : List (Fm PTm 1)}
    (f : PTm 2) (e N U V : PTm 1)
    (he : Δ ⊢[PRAAx] le one e)
    (hn : Δ ⊢[PRAAx] nonzero (product f N (var 0)))
    (hV : Δ ⊢[PRAAx] le one V)
    (hpow : Δ ⊢[PRAAx] bounded
      (embed (power (product (scalar (rootT f e) (rootB f e)) N (var 0)) e)) U V) :
    Δ ⊢[PRAAx] bounded (embed (product f N (var 0))) U V := by
  have rr := root_ratios f e N he hn
  have hrec : Δ ⊢[PRAAx] reciprocalCaps (scalar (rootT f e) (rootB f e))
      (rootT f e) (rootB f e) N (var 0) := by
    unfold reciprocalCaps
    ipra_enter [hi]
    have ab := rr.andE₁.allOpen.wk.impE hi
    simp only [inst2, subst_scalar]
    exact reciprocal_bound ab.andE₁ ab.andE₂
  have hlive : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 (scalar (rootT f e) (rootB f e)) (var 0) (Syn.shift (var 0)))) := by
    ipra_enter [hi]
    have ab := rr.andE₁.allOpen.wk.impE hi
    simp only [inst2, subst_scalar]
    exact scalar_nonzero ab.andE₁ ab.andE₂
  have hb := scaled_product_bound rr.andE₁ rr.andE₂ hrec
  have hmul := bounded_product_one_left hV hb hpow
  have hmul' := bound_congr (embed_multiply _ _).eqSymm (by ipra_ring) (.eqRefl _) hmul
  have heq : Δ ⊢[PRAAx]
      embed (_root_.LeanProofs.IPRA.Analysis.RationalArithmetic.multiply
        (_root_.LeanProofs.IPRA.Analysis.RationalProductNormalization.scaledProduct
          f (scalar (rootT f e) (rootB f e)) e N (var 0))
        (power (product (scalar (rootT f e) (rootB f e)) N (var 0)) e)) ≐
      embed (product f N (var 0)) :=
    embed_equal _ _ (scaled_product_recover (f := f) (e := e) hlive)
  exact bound_congr heq (.eqRefl _) (.eqRefl _) hmul'

/-- 2. Lift an automatic dyadic-root scalar product cap to any rational bound `U_tgt / V_tgt`. -/
theorem auto_dyadic_root_product_bounded_of_scalar {Δ : List (Fm PTm 1)}
    (f : PTm 2) (e N U_c V_c U_tgt V_tgt : PTm 1)
    (he : Δ ⊢[PRAAx] le one e)
    (hn : Δ ⊢[PRAAx] nonzero (product f N (var 0)))
    (hVc : Δ ⊢[PRAAx] le one V_c)
    (hcap_c : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f e) (rootB f e)) N (var 0))) U_c V_c)
    (hVt : Δ ⊢[PRAAx] le one V_tgt)
    (hcross : Δ ⊢[PRAAx] le (pw U_c e * V_tgt) (U_tgt * pw V_c e)) :
    Δ ⊢[PRAAx] bounded (embed (product f N (var 0))) U_tgt V_tgt := by
  have hVm : Δ ⊢[PRAAx] le one (pw V_c e) := pw_one_le hVc e
  have hpow0 := bounded_power
    (embed (product (scalar (rootT f e) (rootB f e)) N (var 0))) U_c V_c e hVc hcap_c
  have hpow := bound_congr (power_embedding _ e).eqSymm (.eqRefl _) (.eqRefl _) hpow0
  have hb := auto_dyadic_root_product_bounded_of_power f e N (pw U_c e) (pw V_c e) he hn hVm hpow
  have h1 := (bounded_embed_iff _ (pw U_c e) hVm).iffMp hb
  exact (bounded_embed_iff _ U_tgt hVt).iffMpr
    (mul_le_of_ratio_le_and_cross_le (zabs (numeratorOf (product f N (var 0))))
      (pw U_c e) (pw V_c e) U_tgt V_tgt (denominatorOf (product f N (var 0))) hVm h1 hcross)

/-- 3. Cleared cross-multiplication test for a nonzero rational product via `root_ratios`. -/
theorem auto_dyadic_root_product_cross_bound {Δ : List (Fm PTm 1)}
    (f : PTm 2) (e N U_c V_c bot top : PTm 1)
    (he : Δ ⊢[PRAAx] le one e)
    (hn : Δ ⊢[PRAAx] nonzero (product f N (var 0)))
    (hVc : Δ ⊢[PRAAx] le one V_c)
    (hcap_c : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f e) (rootB f e)) N (var 0))) U_c V_c)
    (hcross : Δ ⊢[PRAAx] le (pw U_c e * bot) (top * pw V_c e)) :
    Δ ⊢[PRAAx] le (zabs (numeratorOf (product f N (var 0))) * bot)
      (top * denominatorOf (product f N (var 0))) := by
  have hVm : Δ ⊢[PRAAx] le one (pw V_c e) := pw_one_le hVc e
  have hpow0 := bounded_power
    (embed (product (scalar (rootT f e) (rootB f e)) N (var 0))) U_c V_c e hVc hcap_c
  have hpow := bound_congr (power_embedding _ e).eqSymm (.eqRefl _) (.eqRefl _) hpow0
  have hb := auto_dyadic_root_product_bounded_of_power f e N (pw U_c e) (pw V_c e) he hn hVm hpow
  exact cross_bound (product f N (var 0)) (pw U_c e) (pw V_c e) bot top hVm hb hcross

/-- 4. Shifted harmonic root-price upper bound from a rational `under` cap. -/
theorem harmonic_root_price_upper (f : PTm 2) (e D : PTm 1) (i x : PTm n) (a B : ZT n)
    (hy : Γ ⊢[PRAAx] nonzero (inst2 f i x))
    (he : Γ ⊢[PRAAx] le one (Syn.subst (fun _ => x) e))
    (hd : Γ ⊢[PRAAx] le one (Syn.subst (fun _ => x) D))
    (cap : Γ ⊢[PRAAx] under (zabs (numeratorOf (inst2 f i x)))
      (denominatorOf (inst2 f i x)) (Syn.subst (fun _ => x) D) a)
    (hB : Γ ⊢[PRAAx] zle (a + ZT.ofNat (Syn.subst (fun _ => x) e *
      (two * Syn.subst (fun _ => x) D + num 6))) B) :
    let k := Syn.subst (fun _ => x) e
    let d := Syn.subst (fun _ => x) D
    let A := harmonicPrices (rootT f e) (rootB f e) D
    Γ ⊢[PRAAx] zle (ZT.ofNat k * A.val i x) (B + ZT.ofNat (k * d)) := by
  intro k d A
  have h1 := root_prices_of_cap f e D i x a hy he hd cap
  exact zle_mul_sub_of_le_add_shift k d (A.val i x) B
    (zle_root_price_of_cap_le k d (A.val i x) a B h1 hB)

/-- 5. Upper bound on the weighted finite-part logarithm `W * logPrice (part N q) D`. -/
theorem finite_part_logPrice_upper (q D N W : PTm n) (A : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] nonzero q)
    (hA : Γ ⊢[PRAAx] zle (ZT.ofNat W * logPrice q D) A) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * logPrice (part N q) D)
      (A + ZT.ofNat W * (adjustment q N D + ZT.ofNat two)) :=
  zle_add_of_sub_le_right W (logPrice q D) (logPrice (part N q) D) (adjustment q N D) A
    (weighted_change N W hd hq).andE₁ hA

/-- 6. Backward upper bound on `W * logPrice q D` from `W * logPrice (part N q) D`. -/
theorem finite_part_logPrice_lower_back (q D N W : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] nonzero q)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat W * logPrice (part N q) D) B) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * logPrice q D)
      (B - ZT.ofNat W * (adjustment q N D - ZT.ofNat (num 4))) :=
  zle_of_lower_sub_le W (logPrice q D) (logPrice (part N q) D) (adjustment q N D) B
    (weighted_change N W hd hq).andE₂ hB

/-- 7. Nonvanishing of `norm F A m` certified by a separating root of `F`. -/
theorem nonzero_norm_of_separating (F A m y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y)
    (nz : Γ ⊢[PRAAx] neg (RationalMonicKernel.zeroAt A m)) :
    Γ ⊢[PRAAx] nonzero (norm F A m) :=
  nonzero_norm F A m hm len hf ha (domain_of_separating hm len hf root s) nz

/-- 8. Regularity of a family of norms certified by a separating root and live factors. -/
theorem regular_of_separating_live (F m N x y : PTm n) (f : PTm 2)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y)
    (hs : Γ ⊢[PRAAx] shapes f m N x)
    (nz : Γ ⊢[PRAAx] liveFactors f m N x) :
    Γ ⊢[PRAAx] RationalProductValues.regular (norms f) N (arg F m x) :=
  regular_of_live hm len hf (domain_of_separating hm len hf root s) hs nz

/-- 9. Nonvanishing of a monic family comparison certified by a separating root. -/
theorem nonzero_comparison_of_separating (p F A m N x y t : PTm n) (f : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y)
    (hs : Γ ⊢[PRAAx] shapes f m N x)
    (hn : Γ ⊢[PRAAx] nonzero (norm F A m))
    (nz : Γ ⊢[PRAAx] liveFactors f m N x) :
    Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m N x t) m) :=
  nonzero_comparison t hp hm len hf ha hs hn
    (regular_of_separating_live F m N x y f hm len hf root s hs nz)

/-- 10. Fixed-point-free determinant nonvanishing from a separating root and a nonidentity entry. -/
theorem free_of_separating_nontrivial (F G m y i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hne : Γ ⊢[PRAAx] neg (embed (cell G i zero) ≐ embed (cell (constant scalarOne m) i zero))) :
    Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m) :=
  free_of_residue hm len hf hg (domain_of_separating hm len hf root s)
    (nontrivial_of_entry hi hne)

/-- 11. Joint torsion period and fixed-point-free determinant nonvanishing from a separating root. -/
theorem period_and_free_of_separating (F G m y i k_ord : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hne : Γ ⊢[PRAAx] neg (embed (cell G i zero) ≐ embed (cell (constant scalarOne m) i zero)))
    (hord : Γ ⊢[PRAAx] isOne (iterate F G m scalarOne k_ord) m) :
    Γ ⊢[PRAAx] matEq
        (_root_.LeanProofs.IPRA.Analysis.RationalCyclicAction.power
          (multiplicationMatrix F G m) m k_ord) (identityMat m) m m ⋏
      nonzero (determinant (difference (multiplicationMatrix F G m) m) m) :=
  .andI (period_of_residue hm len hf hg hord)
    (free_of_separating_nontrivial F G m y i hm len hf hg root s hi hne)

#print axioms auto_dyadic_root_product_bounded_of_power
#print axioms auto_dyadic_root_product_bounded_of_scalar
#print axioms auto_dyadic_root_product_cross_bound
#print axioms harmonic_root_price_upper
#print axioms finite_part_logPrice_upper
#print axioms finite_part_logPrice_lower_back
#print axioms nonzero_norm_of_separating
#print axioms regular_of_separating_live
#print axioms nonzero_comparison_of_separating
#print axioms free_of_separating_nontrivial
#print axioms period_and_free_of_separating

end LeanProofs.IPRA.Analysis.AutoDyadicRootAndFinitePartCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.AutoDyadicRootAndFinitePartCertificates
  (auto_dyadic_root_product_bounded_of_power auto_dyadic_root_product_bounded_of_scalar)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding (scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductNormalization (rootB rootT)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

/-- 12. Direct `norms` on `a.withConstantScalars` for automatic dyadic-root products
from scalar product caps. -/
theorem direct_autoRootProduct_norms_of_scalar {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (r D e_G N_G U_G V_G e_Z N_Z U_Z V_Z : PTm 1)
    (f_G f_Z : PTm 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (heG : Δ ⊢[PRAAx] le one e_G)
    (hnG : Δ ⊢[PRAAx] nonzero (product f_G N_G (var 0)))
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_G e_G) (rootB f_G e_G)) N_G (var 0))) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le (pw U_G e_G * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G e_G))
    (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hnZ : Δ ⊢[PRAAx] nonzero (product f_Z N_Z (var 0)))
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_Z e_Z) (rootB f_Z e_Z)) N_Z (var 0))) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le (pw U_Z e_Z * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z e_Z)) :
    Δ ⊢[PRAAx] (a.withConstantScalars (product f_G N_G (var 0)) (product f_Z N_Z (var 0))).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (product f_G N_G (var 0)) (product f_Z N_Z (var 0))
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (auto_dyadic_root_product_bounded_of_scalar f_G e_G N_G U_G V_G _ _
      heG hnG hVG_in hcap_cG hVG hcrossG)
    (auto_dyadic_root_product_bounded_of_scalar f_Z e_Z N_Z U_Z V_Z _ _
      heZ hnZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 13. Direct `logBound` on `a.withConstantScalars` for automatic dyadic-root products
from scalar product caps. -/
theorem direct_autoRootProduct_log_of_scalar {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (r P D e_G N_G U_G V_G e_Z N_Z U_Z V_Z : PTm 1)
    (f_G f_Z : PTm 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (heG : Δ ⊢[PRAAx] le one e_G)
    (hnG : Δ ⊢[PRAAx] nonzero (product f_G N_G (var 0)))
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_G e_G) (rootB f_G e_G)) N_G (var 0))) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le (pw U_G e_G * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * pw V_G e_G))
    (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hnZ : Δ ⊢[PRAAx] nonzero (product f_Z N_Z (var 0)))
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_Z e_Z) (rootB f_Z e_Z)) N_Z (var 0))) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le (pw U_Z e_Z * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * pw V_Z e_Z)) :
    Δ ⊢[PRAAx] logBound
      ((a.withConstantScalars (product f_G N_G (var 0)) (product f_Z N_Z (var 0))).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (product f_G N_G (var 0)) (product f_Z N_Z (var 0))
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hnG hnZ hD_rk
    (auto_dyadic_root_product_bounded_of_scalar f_G e_G N_G U_G V_G _ _
      heG hnG hVG_in hcap_cG hVG hcrossG)
    (auto_dyadic_root_product_bounded_of_scalar f_Z e_Z N_Z U_Z V_Z _ _
      heZ hnZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 14. Direct `norms` on `a.withConstantScalars` for automatic dyadic-root products
from direct power caps. -/
theorem direct_autoRootProduct_norms_of_power {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (r D e_G N_G e_Z N_Z : PTm 1)
    (f_G f_Z : PTm 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (heG : Δ ⊢[PRAAx] le one e_G)
    (hnG : Δ ⊢[PRAAx] nonzero (product f_G N_G (var 0)))
    (hpowG : Δ ⊢[PRAAx] bounded
      (embed (power (product (scalar (rootT f_G e_G) (rootB f_G e_G)) N_G (var 0)) e_G))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hnZ : Δ ⊢[PRAAx] nonzero (product f_Z N_Z (var 0)))
    (hpowZ : Δ ⊢[PRAAx] bounded
      (embed (power (product (scalar (rootT f_Z e_Z) (rootB f_Z e_Z)) N_Z (var 0)) e_Z))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    Δ ⊢[PRAAx] (a.withConstantScalars (product f_G N_G (var 0)) (product f_Z N_Z (var 0))).norms r
      (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (product f_G N_G (var 0)) (product f_Z N_Z (var 0))
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (auto_dyadic_root_product_bounded_of_power f_G e_G N_G _ _ heG hnG hVG hpowG)
    (auto_dyadic_root_product_bounded_of_power f_Z e_Z N_Z _ _ heZ hnZ hVZ hpowZ)

/-- 15. Direct `logBound` on `a.withConstantScalars` for automatic dyadic-root products
from direct power caps. -/
theorem direct_autoRootProduct_log_of_power {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (r P D e_G N_G e_Z N_Z : PTm 1)
    (f_G f_Z : PTm 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (heG : Δ ⊢[PRAAx] le one e_G)
    (hnG : Δ ⊢[PRAAx] nonzero (product f_G N_G (var 0)))
    (hpowG : Δ ⊢[PRAAx] bounded
      (embed (power (product (scalar (rootT f_G e_G) (rootB f_G e_G)) N_G (var 0)) e_G))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hnZ : Δ ⊢[PRAAx] nonzero (product f_Z N_Z (var 0)))
    (hpowZ : Δ ⊢[PRAAx] bounded
      (embed (power (product (scalar (rootT f_Z e_Z) (rootB f_Z e_Z)) N_Z (var 0)) e_Z))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    Δ ⊢[PRAAx] logBound
      ((a.withConstantScalars (product f_G N_G (var 0)) (product f_Z N_Z (var 0))).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (product f_G N_G (var 0)) (product f_Z N_Z (var 0))
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    hnG hnZ hD_rk
    (auto_dyadic_root_product_bounded_of_power f_G e_G N_G _ _ heG hnG hVG hpowG)
    (auto_dyadic_root_product_bounded_of_power f_Z e_Z N_Z _ _ heZ hnZ hVZ hpowZ)

/-- 16. All three factor `norms` for scaled split-buffer tables with automatic dyadic-root products. -/
theorem autoRootProductScaledSplit_norms_of_scalar {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (B_P B_Q G_aux m_G : PTm 1) (f_aux : ZT 2) (x N r d_out D : PTm 1)
    (e_G N_G U_G V_G e_Z N_Z U_Z V_Z : PTm 1) (f_G f_Z : PTm 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (heG : Δ ⊢[PRAAx] le one e_G)
    (hnG : Δ ⊢[PRAAx] nonzero (product f_G N_G (var 0)))
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_G e_G) (rootB f_G e_G)) N_G (var 0))) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le (pw U_G e_G *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum *
        pw V_G e_G))
    (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hnZ : Δ ⊢[PRAAx] nonzero (product f_Z N_Z (var 0)))
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_Z e_Z) (rootB f_Z e_Z)) N_Z (var 0))) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le (pw U_Z e_Z *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum *
        pw V_Z e_Z)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars (product f_G N_G (var 0)) (product f_Z N_Z (var 0))).norms r
      (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r d_out).direct_autoRootProduct_norms_of_scalar
    r D e_G N_G U_G V_G e_Z N_Z U_Z V_Z f_G f_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests heG hnG hVG_in hcap_cG hcrossG heZ hnZ hVZ_in hcap_cZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables with automatic dyadic-root products. -/
theorem autoRootProductBinaryAddressed_norms_of_scalar {Δ : List (Fm PTm 1)} (a : CorrectedGramData 1)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm 1)
    (f_aux : ZT 2) (x N r d_out D : PTm 1)
    (e_G N_G U_G V_G e_Z N_Z U_Z V_Z : PTm 1) (f_G f_Z : PTm 2)
    (b : HeightBudget 1) (W A_col B_col C_col D_col s_rem : PTm 1)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)))
    (heG : Δ ⊢[PRAAx] le one e_G)
    (hnG : Δ ⊢[PRAAx] nonzero (product f_G N_G (var 0)))
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_G e_G) (rootB f_G e_G)) N_G (var 0))) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le (pw U_G e_G *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).gammaNum * pw V_G e_G))
    (heZ : Δ ⊢[PRAAx] le one e_Z)
    (hnZ : Δ ⊢[PRAAx] nonzero (product f_Z N_Z (var 0)))
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded
      (embed (product (scalar (rootT f_Z e_Z) (rootB f_Z e_Z)) N_Z (var 0))) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le (pw U_Z e_Z *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r d_out).auxiliary r)).volumeNum * pw V_Z e_Z)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars (product f_G N_G (var 0)) (product f_Z N_Z (var 0))).norms r
      (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData 1 :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.autoRootProductScaledSplit_norms_of_scalar B_P B_Q G_aux m_G f_aux x N r d_out D
    e_G N_G U_G V_G e_Z N_Z U_Z V_Z f_G f_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests heG hnG hVG_in hcap_cG hcrossG heZ hnZ hVZ_in hcap_cZ hcrossZ

#print axioms direct_autoRootProduct_norms_of_scalar
#print axioms direct_autoRootProduct_log_of_scalar
#print axioms direct_autoRootProduct_norms_of_power
#print axioms direct_autoRootProduct_log_of_power
#print axioms autoRootProductScaledSplit_norms_of_scalar
#print axioms autoRootProductBinaryAddressed_norms_of_scalar

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
