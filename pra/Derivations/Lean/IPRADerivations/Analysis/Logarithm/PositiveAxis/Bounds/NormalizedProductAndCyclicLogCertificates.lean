import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.FamilyPlacesAndQuadraticDomainCertificates
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCyclicPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicNormalization
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteUnitRows
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPower
import IPRADerivations.Foundations.NormalizedProductAndCyclicLogBudgets

/-! # Cross-field normalized product, finite-part row, and cyclic/power logarithm certificates

Zero-`GRH` module extending `FamilyPlacesAndQuadraticDomainCertificates` with:
1. Cross-field dyadically normalized rational product bounds
   (`normalized_product_bounded_of_power`, `normalized_product_bounded_of_scalar`,
   `normalized_product_cross_bound`) via `RationalDyadicNormalization`.
2. Finite-part support retention, weighted finite-part row upper/lower shifts,
   unit-factor nonpositivity, and unit-product price congruence
   (`finite_part_under_of_integral_tail`, `finite_family_factors_of_integral`,
   `finiteRow_upper_of_factorRow_and_change`, `finiteRow_lower_of_factorRow_and_change`,
   `unit_finiteRow_and_logPrice_nonpos`, `product_finiteRow_congr_upper`) via
   `RationalFinitePartSupport`, `RationalFiniteRows`, `RationalFiniteUnitRows`,
   and `RationalLogPriceCongruence`.
3. Cyclic difference/power and power-majorant logarithm bounds
   (`cyclic_cap_and_power_under`, `power_majorant_under_weaken`) via
   `RationalCyclicLogarithm`, `RationalCyclicPower`, and `RationalLogarithmPower`.

Structured into two namespaces matching Waves 25–55:
1. `LeanProofs.IPRA.Analysis.NormalizedProductAndCyclicLogCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.NormalizedProductAndCyclicLogCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalL1 (scalarAbs)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (bound_congr bounded_power bounded_product)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (bound)
open _root_.LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding
  (normalized_bound normalized_recover scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cross_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalFinitePart
  (adjustmentRow factors_of_integral family finiteRow finiteRow_one
   logPrice logPrice_one part product_cost row_change under_part)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_embed_iff embed embed_equal embed_multiply scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (scalarFactors under under_cyclic_cap under_cyclic_power under_power_majorant under_weaken)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (integralFactors integralTail nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductNormalization
  (factorCaps positiveRatios)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding
  (power power_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.NormalizedProductAndCyclicLogBudgets
  (mul_le_of_prod_ratio_le_and_cross_le zle_finiteRow_lower_of_change
   zle_finiteRow_upper_of_change)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Cross-field dyadically normalized rational product cap from a direct power cap. -/
theorem normalized_product_bounded_of_power (R : PTm n) (f a b : PTm 2)
    (e N x U_R V_R U_p V_p U_t V_t : PTm n)
    (hVR : Γ ⊢[PRAAx] le one V_R) (hR : Γ ⊢[PRAAx] bounded (embed R) U_R V_R)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) (caps : Γ ⊢[PRAAx] factorCaps f a b e N x)
    (hVp : Γ ⊢[PRAAx] le one V_p)
    (hpow : Γ ⊢[PRAAx] bounded (embed (power (product (scalar a b) N x) e)) U_p V_p)
    (hVt : Γ ⊢[PRAAx] le one V_t)
    (hcross : Γ ⊢[PRAAx] le ((U_R * U_p) * V_t) (U_t * (V_R * V_p))) :
    Γ ⊢[PRAAx] bounded (embed (multiply R (product f N x))) U_t V_t := by
  have hnorm := normalized_bound hVR hR pos caps
  have hmul := bounded_product _ _ _ _ _ _ hVR hVp hnorm hpow
  have hmul' := bound_congr (embed_multiply _ _).eqSymm (.eqRefl _) (.eqRefl _) hmul
  have heq : Γ ⊢[PRAAx]
      embed (multiply (_root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding.normalized R f a b e N x)
        (power (product (scalar a b) N x) e)) ≐
      embed (multiply R (product f N x)) :=
    embed_equal _ _ (rationalEq_of_eq (normalized_recover R f e pos))
  have hb := bound_congr heq (.eqRefl _) (.eqRefl _) hmul'
  have hVp_tot : Γ ⊢[PRAAx] le one (V_R * V_p) := Common.one_le_mul V_R V_p hVR hVp
  have h1 := (bounded_embed_iff _ (U_R * U_p) hVp_tot).iffMp hb
  exact (bounded_embed_iff _ U_t hVt).iffMpr
    (mul_le_of_prod_ratio_le_and_cross_le
      (zabs (numeratorOf (multiply R (product f N x))))
      U_R V_R U_p V_p U_t V_t (denominatorOf (multiply R (product f N x)))
      hVR hVp h1 hcross)

/-- 2. Cross-field dyadically normalized rational product cap from a scalar product cap. -/
theorem normalized_product_bounded_of_scalar (R : PTm n) (f a b : PTm 2)
    (e N x U_R V_R U_c V_c U_t V_t : PTm n)
    (hVR : Γ ⊢[PRAAx] le one V_R) (hR : Γ ⊢[PRAAx] bounded (embed R) U_R V_R)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) (caps : Γ ⊢[PRAAx] factorCaps f a b e N x)
    (hVc : Γ ⊢[PRAAx] le one V_c)
    (hcap_c : Γ ⊢[PRAAx] bounded (embed (product (scalar a b) N x)) U_c V_c)
    (hVt : Γ ⊢[PRAAx] le one V_t)
    (hcross : Γ ⊢[PRAAx] le ((U_R * pw U_c e) * V_t) (U_t * (V_R * pw V_c e))) :
    Γ ⊢[PRAAx] bounded (embed (multiply R (product f N x))) U_t V_t := by
  have hVp : Γ ⊢[PRAAx] le one (pw V_c e) := pw_one_le hVc e
  have hpow0 := bounded_power (embed (product (scalar a b) N x)) U_c V_c e hVc hcap_c
  have hpow := bound_congr (power_embedding _ e).eqSymm (.eqRefl _) (.eqRefl _) hpow0
  exact normalized_product_bounded_of_power R f a b e N x U_R V_R (pw U_c e) (pw V_c e) U_t V_t
    hVR hR pos caps hVp hpow hVt hcross

/-- 3. Cleared cross-bound for a cross-field dyadically normalized rational product. -/
theorem normalized_product_cross_bound (R : PTm n) (f a b : PTm 2)
    (e N x U_R V_R U_c V_c U_t V_t bot top : PTm n)
    (hVR : Γ ⊢[PRAAx] le one V_R) (hR : Γ ⊢[PRAAx] bounded (embed R) U_R V_R)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) (caps : Γ ⊢[PRAAx] factorCaps f a b e N x)
    (hVc : Γ ⊢[PRAAx] le one V_c)
    (hcap_c : Γ ⊢[PRAAx] bounded (embed (product (scalar a b) N x)) U_c V_c)
    (hVt : Γ ⊢[PRAAx] le one V_t)
    (hcross : Γ ⊢[PRAAx] le ((U_R * pw U_c e) * V_t) (U_t * (V_R * pw V_c e)))
    (hstep : Γ ⊢[PRAAx] le (U_t * bot) (top * V_t)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf (multiply R (product f N x))) * bot)
      (top * denominatorOf (multiply R (product f N x))) :=
  cross_bound _ U_t V_t bot top hVt
    (normalized_product_bounded_of_scalar R f a b e N x U_R V_R U_c V_c U_t V_t
      hVR hR pos caps hVc hcap_c hVt hcross)
    hstep

/-- 4. Retain and weaken a logarithmic price on a finite part under an integral tail. -/
theorem finite_part_under_of_integral_tail (q N D : PTm n) (a B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] integralTail q N)
    (price : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a)
    (hab : Γ ⊢[PRAAx] zle a B) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf (part N q))) (denominatorOf (part N q)) D B :=
  under_weaken hD (under_part h price) hab

/-- 5. Retain factor-row logarithmic prices across a finite-part family under integrality beyond `N`. -/
theorem finite_family_factors_of_integral (f : PTm 2) (A : ZB) (m u N D z : PTm n)
    (cost : Γ ⊢[PRAAx] scalarFactors f A m u D z)
    (h : Γ ⊢[PRAAx] integralFactors f m u N) :
    Γ ⊢[PRAAx] scalarFactors (family f) A m (pairT N u) D z :=
  factors_of_integral cost h

/-- 6. Upper bound on a weighted `finiteRow` from `factorRow` and `adjustmentRow`. -/
theorem finiteRow_upper_of_factorRow_and_change {Δ : List (Fm PTm 2)}
    (f : PTm 2) (u N D : PTm 1) (W : PTm 2) (A C : ZT 2)
    (hd : Δ ⊢[PRAAx] le one (Syn.shift D))
    (hq : Δ ⊢[PRAAx] nonzero (inst2 f (var 0) (Syn.shift u)))
    (hold : Δ ⊢[PRAAx] zle (ZT.ofNat W *
      (_root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate.factorRow f u D).val (var 0) (var 1)) A)
    (hchg : Δ ⊢[PRAAx] zle (ZT.ofNat W * (adjustmentRow f u N D).val (var 0) (var 1)) C) :
    Δ ⊢[PRAAx] zle (ZT.ofNat W * (finiteRow f u N D).val (var 0) (var 1))
      (A + C + ZT.ofNat (two * W)) :=
  zle_finiteRow_upper_of_change W _ _ _ A C (row_change f u N D W hd hq).andE₁ hold hchg

/-- 7. Upper bound on a weighted `factorRow` recovered from `finiteRow` and `adjustmentRow`. -/
theorem finiteRow_lower_of_factorRow_and_change {Δ : List (Fm PTm 2)}
    (f : PTm 2) (u N D : PTm 1) (W : PTm 2) (B C : ZT 2)
    (hd : Δ ⊢[PRAAx] le one (Syn.shift D))
    (hq : Δ ⊢[PRAAx] nonzero (inst2 f (var 0) (Syn.shift u)))
    (hnext : Δ ⊢[PRAAx] zle (ZT.ofNat W * (finiteRow f u N D).val (var 0) (var 1)) B)
    (hchg : Δ ⊢[PRAAx] zle C (ZT.ofNat W * (adjustmentRow f u N D).val (var 0) (var 1))) :
    Δ ⊢[PRAAx] zle (ZT.ofNat W *
      (_root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate.factorRow f u D).val (var 0) (var 1))
      (B - C + ZT.ofNat (num 4 * W)) :=
  zle_finiteRow_lower_of_change W _ _ _ B C (row_change f u N D W hd hq).andE₂ hnext hchg

/-- 8. Joint nonpositivity of the unit finite-part `logPrice` and `finiteRow`. -/
theorem unit_finiteRow_and_logPrice_nonpos (u N D : PTm 1) (N' D' i x : PTm n) :
    Γ ⊢[PRAAx] zle (logPrice (part N' scalarOne) D') (ZT.ofNat zero) ⋏
      zle ((finiteRow scalarOne u N D).val i x) (ZT.ofNat zero) :=
  .andI (logPrice_one N' D') (finiteRow_one u N D i x)

/-- 9. Transfer an upper bound on a product `finiteRow` through left multiplication by `1`. -/
theorem product_finiteRow_congr_upper {Δ : List (Fm PTm 2)}
    (a b : PTm 2) (u N D : PTm 1) (B : ZT 2)
    (hb : Δ ⊢[PRAAx] zle ((finiteRow (multiply a b) u N D).val (var 0) (var 1)) B) :
    Δ ⊢[PRAAx] zle ((finiteRow (multiply scalarOne (multiply a b)) u N D).val (var 0) (var 1)) B :=
  IntOrder.zle_congr (ZT.toZ_eq (product_cost a b u N D)).symm rfl hb

/-- 10. Joint weakened logarithm bounds for a cyclic difference cap and a cyclic power. -/
theorem cyclic_cap_and_power_under (c B_cap D k f : PTm n) (a a_pow B₁ B₂ : ZT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) one a)
    (hb : Γ ⊢[PRAAx] under B_cap one D a_pow)
    (hB₁ : Γ ⊢[PRAAx] zle (ZT.ofNat two * a + ZT.ofNat (two * f)) B₁)
    (hB₂ : Γ ⊢[PRAAx] zle (ZT.ofNat k * a_pow + ZT.ofNat (two * f * D)) B₂) :
    let q₁ := multiply (multiply c c) (bound (natCode one) f)
    let q₂ := bound (natCode (pw B_cap k)) f
    Γ ⊢[PRAAx] under (zabs (numeratorOf q₁)) (denominatorOf q₁) one B₁ ⋏
      under (zabs (numeratorOf q₂)) (denominatorOf q₂) D B₂ :=
  .andI (under_weaken (le_refl one) (under_cyclic_cap f hc) hB₁)
    (under_weaken hd (under_cyclic_power k f hd hb) hB₂)

/-- 11. Weakened logarithm bound for a rational product majorized by a scalar power. -/
theorem power_majorant_under_weaken (x y c D k : PTm n) (a b B : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (nz : Γ ⊢[PRAAx] nonzero c)
    (hbd : Γ ⊢[PRAAx] rationalLE (scalarAbs c) (power x k))
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (hy : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D b)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat k * (a + b)) B) :
    let q := multiply c (power y k)
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D B :=
  under_weaken hd (under_power_majorant hd nz hbd hx hy) hB

#print axioms normalized_product_bounded_of_power
#print axioms normalized_product_bounded_of_scalar
#print axioms normalized_product_cross_bound
#print axioms finite_part_under_of_integral_tail
#print axioms finite_family_factors_of_integral
#print axioms finiteRow_upper_of_factorRow_and_change
#print axioms finiteRow_lower_of_factorRow_and_change
#print axioms unit_finiteRow_and_logPrice_nonpos
#print axioms product_finiteRow_congr_upper
#print axioms cyclic_cap_and_power_under
#print axioms power_majorant_under_weaken

end LeanProofs.IPRA.Analysis.NormalizedProductAndCyclicLogCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.NormalizedProductAndCyclicLogCertificates
  (normalized_product_bounded_of_power normalized_product_bounded_of_scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalDyadicRounding (scalar)
open _root_.LeanProofs.IPRA.Analysis.RationalFiniteProduct (product)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalProductNormalization
  (factorCaps positiveRatios)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withConstantScalars` for cross-field normalized rational products
from scalar product caps. -/
theorem direct_normalizedProduct_norms_of_scalar (a : CorrectedGramData n)
    (r D R_G e_G N_G x_G U_RG V_RG U_G V_G R_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z : PTm n)
    (f_G a_G b_G f_Z a_Z b_Z : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hVRG : Δ ⊢[PRAAx] le one V_RG) (hRG : Δ ⊢[PRAAx] bounded (embed R_G) U_RG V_RG)
    (hposG : Δ ⊢[PRAAx] positiveRatios a_G b_G N_G x_G)
    (hcapsG : Δ ⊢[PRAAx] factorCaps f_G a_G b_G e_G N_G x_G)
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded (embed (product (scalar a_G b_G) N_G x_G)) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le ((U_RG * pw U_G e_G) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (V_RG * pw V_G e_G)))
    (hVRZ : Δ ⊢[PRAAx] le one V_RZ) (hRZ : Δ ⊢[PRAAx] bounded (embed R_Z) U_RZ V_RZ)
    (hposZ : Δ ⊢[PRAAx] positiveRatios a_Z b_Z N_Z x_Z)
    (hcapsZ : Δ ⊢[PRAAx] factorCaps f_Z a_Z b_Z e_Z N_Z x_Z)
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded (embed (product (scalar a_Z b_Z) N_Z x_Z)) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le ((U_RZ * pw U_Z e_Z) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (V_RZ * pw V_Z e_Z))) :
    Δ ⊢[PRAAx] (a.withConstantScalars (multiply R_G (product f_G N_G x_G))
      (multiply R_Z (product f_Z N_Z x_Z))).norms r (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (multiply R_G (product f_G N_G x_G)) (multiply R_Z (product f_Z N_Z x_Z))
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (normalized_product_bounded_of_scalar R_G f_G a_G b_G e_G N_G x_G U_RG V_RG U_G V_G _ _
      hVRG hRG hposG hcapsG hVG_in hcap_cG hVG hcrossG)
    (normalized_product_bounded_of_scalar R_Z f_Z a_Z b_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z _ _
      hVRZ hRZ hposZ hcapsZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 13. Direct `logBound` on `a.withConstantScalars` for cross-field normalized rational products
from scalar product caps. -/
theorem direct_normalizedProduct_log_of_scalar (a : CorrectedGramData n)
    (r P D R_G e_G N_G x_G U_RG V_RG U_G V_G R_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z : PTm n)
    (f_G a_G b_G f_Z a_Z b_Z : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hnG : Δ ⊢[PRAAx] nonzero (multiply R_G (product f_G N_G x_G)))
    (hnZ : Δ ⊢[PRAAx] nonzero (multiply R_Z (product f_Z N_Z x_Z)))
    (hVRG : Δ ⊢[PRAAx] le one V_RG) (hRG : Δ ⊢[PRAAx] bounded (embed R_G) U_RG V_RG)
    (hposG : Δ ⊢[PRAAx] positiveRatios a_G b_G N_G x_G)
    (hcapsG : Δ ⊢[PRAAx] factorCaps f_G a_G b_G e_G N_G x_G)
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded (embed (product (scalar a_G b_G) N_G x_G)) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le ((U_RG * pw U_G e_G) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (V_RG * pw V_G e_G)))
    (hVRZ : Δ ⊢[PRAAx] le one V_RZ) (hRZ : Δ ⊢[PRAAx] bounded (embed R_Z) U_RZ V_RZ)
    (hposZ : Δ ⊢[PRAAx] positiveRatios a_Z b_Z N_Z x_Z)
    (hcapsZ : Δ ⊢[PRAAx] factorCaps f_Z a_Z b_Z e_Z N_Z x_Z)
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded (embed (product (scalar a_Z b_Z) N_Z x_Z)) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le ((U_RZ * pw U_Z e_Z) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (V_RZ * pw V_Z e_Z))) :
    Δ ⊢[PRAAx] logBound
      ((a.withConstantScalars (multiply R_G (product f_G N_G x_G))
        (multiply R_Z (product f_Z N_Z x_Z))).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (multiply R_G (product f_G N_G x_G)) (multiply R_Z (product f_Z N_Z x_Z))
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hnG hnZ hD_rk
    (normalized_product_bounded_of_scalar R_G f_G a_G b_G e_G N_G x_G U_RG V_RG U_G V_G _ _
      hVRG hRG hposG hcapsG hVG_in hcap_cG hVG hcrossG)
    (normalized_product_bounded_of_scalar R_Z f_Z a_Z b_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z _ _
      hVRZ hRZ hposZ hcapsZ hVZ_in hcap_cZ hVZ hcrossZ)

/-- 14. Direct `norms` on `a.withConstantScalars` for cross-field normalized rational products
from direct power caps. -/
theorem direct_normalizedProduct_norms_of_power (a : CorrectedGramData n)
    (r D R_G e_G N_G x_G U_RG V_RG U_pG V_pG R_Z e_Z N_Z x_Z U_RZ V_RZ U_pZ V_pZ : PTm n)
    (f_G a_G b_G f_Z a_Z b_Z : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hVRG : Δ ⊢[PRAAx] le one V_RG) (hRG : Δ ⊢[PRAAx] bounded (embed R_G) U_RG V_RG)
    (hposG : Δ ⊢[PRAAx] positiveRatios a_G b_G N_G x_G)
    (hcapsG : Δ ⊢[PRAAx] factorCaps f_G a_G b_G e_G N_G x_G)
    (hVpG : Δ ⊢[PRAAx] le one V_pG)
    (hpowG : Δ ⊢[PRAAx] bounded (embed (power (product (scalar a_G b_G) N_G x_G) e_G)) U_pG V_pG)
    (hcrossG : Δ ⊢[PRAAx] le ((U_RG * U_pG) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (V_RG * V_pG)))
    (hVRZ : Δ ⊢[PRAAx] le one V_RZ) (hRZ : Δ ⊢[PRAAx] bounded (embed R_Z) U_RZ V_RZ)
    (hposZ : Δ ⊢[PRAAx] positiveRatios a_Z b_Z N_Z x_Z)
    (hcapsZ : Δ ⊢[PRAAx] factorCaps f_Z a_Z b_Z e_Z N_Z x_Z)
    (hVpZ : Δ ⊢[PRAAx] le one V_pZ)
    (hpowZ : Δ ⊢[PRAAx] bounded (embed (power (product (scalar a_Z b_Z) N_Z x_Z) e_Z)) U_pZ V_pZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((U_RZ * U_pZ) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (V_RZ * V_pZ))) :
    Δ ⊢[PRAAx] (a.withConstantScalars (multiply R_G (product f_G N_G x_G))
      (multiply R_Z (product f_Z N_Z x_Z))).norms r (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict
    (multiply R_G (product f_G N_G x_G)) (multiply R_Z (product f_Z N_Z x_Z))
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    (normalized_product_bounded_of_power R_G f_G a_G b_G e_G N_G x_G U_RG V_RG U_pG V_pG _ _
      hVRG hRG hposG hcapsG hVpG hpowG hVG hcrossG)
    (normalized_product_bounded_of_power R_Z f_Z a_Z b_Z e_Z N_Z x_Z U_RZ V_RZ U_pZ V_pZ _ _
      hVRZ hRZ hposZ hcapsZ hVpZ hpowZ hVZ hcrossZ)

/-- 15. Direct `logBound` on `a.withConstantScalars` for cross-field normalized rational products
from direct power caps. -/
theorem direct_normalizedProduct_log_of_power (a : CorrectedGramData n)
    (r P D R_G e_G N_G x_G U_RG V_RG U_pG V_pG R_Z e_Z N_Z x_Z U_RZ V_RZ U_pZ V_pZ : PTm n)
    (f_G a_G b_G f_Z a_Z b_Z : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hnG : Δ ⊢[PRAAx] nonzero (multiply R_G (product f_G N_G x_G)))
    (hnZ : Δ ⊢[PRAAx] nonzero (multiply R_Z (product f_Z N_Z x_Z)))
    (hVRG : Δ ⊢[PRAAx] le one V_RG) (hRG : Δ ⊢[PRAAx] bounded (embed R_G) U_RG V_RG)
    (hposG : Δ ⊢[PRAAx] positiveRatios a_G b_G N_G x_G)
    (hcapsG : Δ ⊢[PRAAx] factorCaps f_G a_G b_G e_G N_G x_G)
    (hVpG : Δ ⊢[PRAAx] le one V_pG)
    (hpowG : Δ ⊢[PRAAx] bounded (embed (power (product (scalar a_G b_G) N_G x_G) e_G)) U_pG V_pG)
    (hcrossG : Δ ⊢[PRAAx] le ((U_RG * U_pG) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * (V_RG * V_pG)))
    (hVRZ : Δ ⊢[PRAAx] le one V_RZ) (hRZ : Δ ⊢[PRAAx] bounded (embed R_Z) U_RZ V_RZ)
    (hposZ : Δ ⊢[PRAAx] positiveRatios a_Z b_Z N_Z x_Z)
    (hcapsZ : Δ ⊢[PRAAx] factorCaps f_Z a_Z b_Z e_Z N_Z x_Z)
    (hVpZ : Δ ⊢[PRAAx] le one V_pZ)
    (hpowZ : Δ ⊢[PRAAx] bounded (embed (power (product (scalar a_Z b_Z) N_Z x_Z) e_Z)) U_pZ V_pZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((U_RZ * U_pZ) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * (V_RZ * V_pZ))) :
    Δ ⊢[PRAAx] logBound
      ((a.withConstantScalars (multiply R_G (product f_G N_G x_G))
        (multiply R_Z (product f_Z N_Z x_Z))).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).gammaDen := pos.andE₂.andE₂.andE₁
  have hVZ : Δ ⊢[PRAAx] le one (toGramRates b D (a.auxiliary r)).volumeDen := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict
    (multiply R_G (product f_G N_G x_G)) (multiply R_Z (product f_Z N_Z x_Z))
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hnG hnZ hD_rk
    (normalized_product_bounded_of_power R_G f_G a_G b_G e_G N_G x_G U_RG V_RG U_pG V_pG _ _
      hVRG hRG hposG hcapsG hVpG hpowG hVG hcrossG)
    (normalized_product_bounded_of_power R_Z f_Z a_Z b_Z e_Z N_Z x_Z U_RZ V_RZ U_pZ V_pZ _ _
      hVRZ hRZ hposZ hcapsZ hVpZ hpowZ hVZ hcrossZ)

/-- 16. All three factor `norms` for scaled split-buffer tables with cross-field normalized products. -/
theorem normalizedProductScaledSplit_norms_of_scalar (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (r D R_G e_G N_G x_G U_RG V_RG U_G V_G R_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z : PTm n)
    (f_G a_G b_G f_Z a_Z b_Z : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)))
    (hVRG : Δ ⊢[PRAAx] le one V_RG) (hRG : Δ ⊢[PRAAx] bounded (embed R_G) U_RG V_RG)
    (hposG : Δ ⊢[PRAAx] positiveRatios a_G b_G N_G x_G)
    (hcapsG : Δ ⊢[PRAAx] factorCaps f_G a_G b_G e_G N_G x_G)
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded (embed (product (scalar a_G b_G) N_G x_G)) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le ((U_RG * pw U_G e_G) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaNum *
        (V_RG * pw V_G e_G)))
    (hVRZ : Δ ⊢[PRAAx] le one V_RZ) (hRZ : Δ ⊢[PRAAx] bounded (embed R_Z) U_RZ V_RZ)
    (hposZ : Δ ⊢[PRAAx] positiveRatios a_Z b_Z N_Z x_Z)
    (hcapsZ : Δ ⊢[PRAAx] factorCaps f_Z a_Z b_Z e_Z N_Z x_Z)
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded (embed (product (scalar a_Z b_Z) N_Z x_Z)) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le ((U_RZ * pw U_Z e_Z) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeNum *
        (V_RZ * pw V_Z e_Z))) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars (multiply R_G (product f_G N_G x_G))
      (multiply R_Z (product f_Z N_Z x_Z))).norms r (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).direct_normalizedProduct_norms_of_scalar
    r D R_G e_G N_G x_G U_RG V_RG U_G V_G R_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z
    f_G a_G b_G f_Z a_Z b_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hVRG hRG hposG hcapsG hVG_in hcap_cG hcrossG
    hVRZ hRZ hposZ hcapsZ hVZ_in hcap_cZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables with cross-field normalized products. -/
theorem normalizedProductBinaryAddressed_norms_of_scalar (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (r D R_G e_G N_G x_G U_RG V_RG U_G V_G R_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z : PTm n)
    (f_G a_G b_G f_Z a_Z b_Z : PTm 2)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)))
    (hVRG : Δ ⊢[PRAAx] le one V_RG) (hRG : Δ ⊢[PRAAx] bounded (embed R_G) U_RG V_RG)
    (hposG : Δ ⊢[PRAAx] positiveRatios a_G b_G N_G x_G)
    (hcapsG : Δ ⊢[PRAAx] factorCaps f_G a_G b_G e_G N_G x_G)
    (hVG_in : Δ ⊢[PRAAx] le one V_G)
    (hcap_cG : Δ ⊢[PRAAx] bounded (embed (product (scalar a_G b_G) N_G x_G)) U_G V_G)
    (hcrossG : Δ ⊢[PRAAx] le ((U_RG * pw U_G e_G) *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaNum * (V_RG * pw V_G e_G)))
    (hVRZ : Δ ⊢[PRAAx] le one V_RZ) (hRZ : Δ ⊢[PRAAx] bounded (embed R_Z) U_RZ V_RZ)
    (hposZ : Δ ⊢[PRAAx] positiveRatios a_Z b_Z N_Z x_Z)
    (hcapsZ : Δ ⊢[PRAAx] factorCaps f_Z a_Z b_Z e_Z N_Z x_Z)
    (hVZ_in : Δ ⊢[PRAAx] le one V_Z)
    (hcap_cZ : Δ ⊢[PRAAx] bounded (embed (product (scalar a_Z b_Z) N_Z x_Z)) U_Z V_Z)
    (hcrossZ : Δ ⊢[PRAAx] le ((U_RZ * pw U_Z e_Z) *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeNum * (V_RZ * pw V_Z e_Z))) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars (multiply R_G (product f_G N_G x_G))
      (multiply R_Z (product f_Z N_Z x_Z))).norms r (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.normalizedProductScaledSplit_norms_of_scalar B_P B_Q G_aux m_G f_aux x N r_t d_out
    r D R_G e_G N_G x_G U_RG V_RG U_G V_G R_Z e_Z N_Z x_Z U_RZ V_RZ U_Z V_Z
    f_G a_G b_G f_Z a_Z b_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hVRG hRG hposG hcapsG hVG_in hcap_cG hcrossG
    hVRZ hRZ hposZ hcapsZ hVZ_in hcap_cZ hcrossZ

#print axioms direct_normalizedProduct_norms_of_scalar
#print axioms direct_normalizedProduct_log_of_scalar
#print axioms direct_normalizedProduct_norms_of_power
#print axioms direct_normalizedProduct_log_of_power
#print axioms normalizedProductScaledSplit_norms_of_scalar
#print axioms normalizedProductBinaryAddressed_norms_of_scalar

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
