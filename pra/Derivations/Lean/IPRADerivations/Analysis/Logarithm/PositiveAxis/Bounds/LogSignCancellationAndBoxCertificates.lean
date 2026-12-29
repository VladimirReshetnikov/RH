import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.NormalizedProductAndCyclicLogCertificates
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicCeiling
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmBoxScale
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmBudget
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCancellation
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFloorBound
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductCost
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmSign
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmSquaredCharge
import IPRADerivations.Foundations.LogSignCancellationAndBoxBudgets

/-! # Logarithm sign, common-term cancellation, shifted-floor, and box-budget certificates

Zero-`GRH` module extending `NormalizedProductAndCyclicLogCertificates` with:
1. Pure logarithmic-to-rational embedding bounds (`bounded_of_under_and_recip_nonpos`,
   `bounded_of_under_le_neg_recip`), common-term cancellation
   (`bounded_of_cancelled_comparison`), and shifted-floor scale change
   (`bounded_of_shifted_floor_under`) via `RationalLogarithmSign`,
   `RationalLogarithmCancellation`, and `RationalLogarithmFloorBound`.
2. Box-rate sandwiches and scale transfer (`boxRate_sandwich_le`,
   `boxRate_greatest_of_scale`), enclosure budget transitivity
   (`enclosure_budget_price_trans`), squared-charge column allowances
   (`scaled_square_remaining_bound`, `allowance_nonneg_and_power_ceiling`),
   product-cost monotonicity (`product_cost_and_mono`), and cubic dyadic ceilings
   (`cube_power_ceiling_of_dyadic`).

Structured into two namespaces matching Waves 25–56:
1. `LeanProofs.IPRA.Analysis.LogSignCancellationAndBoxCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.LogSignCancellationAndBoxCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic (sign)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (bounded_embed_iff embed)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (Enclosure allowance allowance_spec bottom boxCost boxRate box_greatest box_scale
   cross_le_of_under_nonpos cube_power_ceiling productCost productCost_mono
   product_cost remaining remaining_of_rate scaled_square singleRate single_bounds
   top under under_comparison under_shifted_floor)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.LogSignCancellationAndBoxBudgets
  (zle_box_single_sandwich zle_cancel_sum_nonpos zle_mul_le_of_budget_trans
   zle_scaled_square_budget_slack zle_shifted_floor_sum_nonpos zle_sum_nonpos_of_le_neg)
open _root_.LeanProofs.IPRA.Foundations.SignedFloor (zfloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Recover `bounded (embed q) U_t V_t` from two `under` bounds summing to `≤ 0`. -/
theorem bounded_of_under_and_recip_nonpos (q D U_t V_t : PTm n) (a b : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hq : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a)
    (hinv : Γ ⊢[PRAAx] under V_t U_t D b)
    (hnonpos : Γ ⊢[PRAAx] zle (a + b) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] bounded (embed q) U_t V_t :=
  (bounded_embed_iff q U_t hVt).iffMpr (cross_le_of_under_nonpos hd hq hinv hnonpos)

/-- 2. Recover `bounded (embed q) U_t V_t` when `a ≤ -b`. -/
theorem bounded_of_under_le_neg_recip (q D U_t V_t : PTm n) (a b : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hq : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a)
    (hinv : Γ ⊢[PRAAx] under V_t U_t D b)
    (hle : Γ ⊢[PRAAx] zle a (-b)) :
    Γ ⊢[PRAAx] bounded (embed q) U_t V_t :=
  bounded_of_under_and_recip_nonpos q D U_t V_t a b hd hVt hq hinv
    (zle_sum_nonpos_of_le_neg a b hle)

/-- 3. Recover `bounded (embed q) U_t V_t` after cancelling a common signed logarithmic term `c`. -/
theorem bounded_of_cancelled_comparison (q A B C D T X U_t V_t : PTm n) (c r s b : ZT n)
    (ht : Γ ⊢[PRAAx] le one T) (nz : Γ ⊢[PRAAx] nonzero q)
    (cmp : Γ ⊢[PRAAx] le (zabs (numeratorOf q) * (B * C))
      (denominatorOf q * (pw two X * (A * D))))
    (htop : Γ ⊢[PRAAx] under A B T (c + r))
    (hbot : Γ ⊢[PRAAx] under D C T (s - c))
    (hVt : Γ ⊢[PRAAx] le one V_t)
    (hinv : Γ ⊢[PRAAx] under V_t U_t T b)
    (hfit : Γ ⊢[PRAAx] zle (ZT.ofNat (X * T) + r + s) (-b)) :
    Γ ⊢[PRAAx] bounded (embed q) U_t V_t :=
  bounded_of_under_and_recip_nonpos q T U_t V_t (ZT.ofNat (X * T) + r + s) b ht hVt
    (under_comparison ht nz cmp htop hbot) hinv
    (zle_cancel_sum_nonpos X T r s b hfit)

/-- 4. Recover `bounded (embed q) U_t V_t` via a shifted-floor scale change. -/
theorem bounded_of_shifted_floor_under (q C D W u U_t V_t : PTm n) (a x b : ZT n)
    (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D) (hW : Γ ⊢[PRAAx] le one W)
    (hq : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) C a)
    (hfit : Γ ⊢[PRAAx] zle (ZT.ofNat W * (a * ZT.ofNat D + ZT.ofNat (C * succ u)))
      (ZT.ofNat C * x))
    (hVt : Γ ⊢[PRAAx] le one V_t)
    (hinv : Γ ⊢[PRAAx] under V_t U_t D b)
    (hsum : Γ ⊢[PRAAx] zle (zfloor x W) (ZT.ofNat u - b)) :
    Γ ⊢[PRAAx] bounded (embed q) U_t V_t :=
  bounded_of_under_and_recip_nonpos q D U_t V_t (zfloor x W - ZT.ofNat u) b hD hVt
    (under_shifted_floor hC hD hW hq hfit) hinv
    (zle_shifted_floor_sum_nonpos u (zfloor x W) b hsum)

/-- 5. Two-sided sandwich for `boxRate` against `singleRate` and any upper bound `c`. -/
theorem boxRate_sandwich_le (x q K k d : PTm n) (v c : ZT n)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le one k)
    (hc : Γ ⊢[PRAAx] zle (singleRate x q K d v + ZT.ofNat one) c) :
    let b := boxRate x q K k (zfloor (ZT.ofNat k * (ZT.ofNat K * v)) d)
    Γ ⊢[PRAAx] zle (singleRate x q K d v) b ⋏ zle b c := by
  intro b
  have sb := single_bounds x q K v hd hk
  exact .andI sb.andE₁ (zle_box_single_sandwich (singleRate x q K d v) b c sb.andE₂ hc)

/-- 6. Lower bound on `boxRate` directly from a column-independent common-scale comparison. -/
theorem boxRate_greatest_of_scale (x q K k d : PTm n) (v r : ZT n)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat d * (boxCost x q K + r + ZT.ofNat two))
      (ZT.ofNat K * v)) :
    Γ ⊢[PRAAx] zle r (boxRate x q K k (zfloor (ZT.ofNat k * (ZT.ofNat K * v)) d)) :=
  box_greatest x q K hk (box_scale x q K v r hd hk fit)

/-- 7. Transfer a sufficient enclosure budget to a larger target `w'` and extract the natural test. -/
theorem enclosure_budget_price_trans (s : Enclosure n) (D B : PTm n) (w w' : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] s.valid D) (h : Γ ⊢[PRAAx] s.budget D B w)
    (hw : Γ ⊢[PRAAx] zle w w') :
    Γ ⊢[PRAAx] zle (ZT.ofNat B * s.price) w' ⋏ s.test D (zfloor w' B) := by
  have h1 := zle_mul_le_of_budget_trans B s.price w w' (Enclosure.sufficient hd hb hs h) hw
  exact .andI h1 (Enclosure.necessary hd hb hs h1)

/-- 8. Lower bound on `remaining` for a scaled squared radius with slack `c ≤ d`. -/
theorem scaled_square_remaining_bound (x A B m q D r : PTm n) (a t b c d : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] bounded (embed x) (A * m) (B * one))
    (ge : Γ ⊢[PRAAx] le B A) (price : Γ ⊢[PRAAx] under A B D a)
    (size : Γ ⊢[PRAAx] under (q * (m * m)) one D t)
    (hcost : Γ ⊢[PRAAx] zle (ZT.ofNat r * (t + (a + a) + b + ZT.ofNat (succ two))) c)
    (hslack : Γ ⊢[PRAAx] zle c d) :
    Γ ⊢[PRAAx] zle b (remaining (multiply (natCode q) (multiply x x)) D r d) :=
  remaining_of_rate hd hr (scaled_square hd h ge price size)
    (zle_scaled_square_budget_slack r t a b c d hcost hslack)

/-- 9. Nonnegative sign and power-ceiling bound for the computed column allowance. -/
theorem allowance_nonneg_and_power_ceiling (x D r : PTm n) (c : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one r) :
    let R := allowance x D r c
    Γ ⊢[PRAAx] sign R ⋏
      rationalLE (_root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding.power
        (multiply x R) r) (normalize (ZT.ofNat (top D c)) (bottom D c)) :=
  allowance_spec x c hd hr

/-- 10. Combine `product_cost` with monotonicity into a single total-error bound `t_tot`. -/
theorem product_cost_and_mono (f g : PTm 2) (x y z w N E V M F t t_tot : PTm n)
    (hd : Γ ⊢[PRAAx] le one (M * F))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      productCost (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
        (inst2 g (var 0) (Syn.shift z)) (inst2 g (var 0) (Syn.shift w))
        (Syn.shift E) (Syn.shift V) (Syn.shift M) (Syn.shift F) (Syn.shift t)))
    (ht : Γ ⊢[PRAAx] le (N * t) t_tot) :
    Γ ⊢[PRAAx] productCost (ap2 (prodF f) N x) (ap2 (sumF g) N y)
      (ap2 (sumF g) N z) (ap2 (sumF g) N w) E V M F t_tot :=
  productCost_mono hd ht (product_cost f g x y z w N E V M F t hd h)

/-- 11. Cubic dyadic power ceiling with slack `a ≤ a'`. -/
theorem cube_power_ceiling_of_dyadic (b D W q e : PTm n) (a a' : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (base : Γ ⊢[PRAAx] le q (pw two W))
    (height : Γ ⊢[PRAAx] le b (pw q e))
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (D * (num 3 * W * e))) a)
    (hslack : Γ ⊢[PRAAx] zle a a') :
    Γ ⊢[PRAAx] rationalLE (natCode (b * (pw q e * pw q e)))
      (normalize (ZT.ofNat (top D a')) (bottom D a')) :=
  cube_power_ceiling hd base height (IntOrder.zle_trans fit hslack)

#print axioms bounded_of_under_and_recip_nonpos
#print axioms bounded_of_under_le_neg_recip
#print axioms bounded_of_cancelled_comparison
#print axioms bounded_of_shifted_floor_under
#print axioms boxRate_sandwich_le
#print axioms boxRate_greatest_of_scale
#print axioms enclosure_budget_price_trans
#print axioms scaled_square_remaining_bound
#print axioms allowance_nonneg_and_power_ceiling
#print axioms product_cost_and_mono
#print axioms cube_power_ceiling_of_dyadic

end LeanProofs.IPRA.Analysis.LogSignCancellationAndBoxCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.LogSignCancellationAndBoxCertificates
  (bounded_of_cancelled_comparison bounded_of_under_and_recip_nonpos)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound under)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withConstantScalars q_G q_Z` from pure logarithmic bounds. -/
theorem direct_logSign_norms (a : CorrectedGramData n)
    (q_G q_Z r D T_G T_Z : PTm n) (a_G b_G a_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hTG : Δ ⊢[PRAAx] le one T_G)
    (hqG : Δ ⊢[PRAAx] under (zabs (numeratorOf q_G)) (denominatorOf q_G) T_G a_G)
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum T_G b_G)
    (hsumG : Δ ⊢[PRAAx] zle (a_G + b_G) (ZT.ofNat zero))
    (hTZ : Δ ⊢[PRAAx] le one T_Z)
    (hqZ : Δ ⊢[PRAAx] under (zabs (numeratorOf q_Z)) (denominatorOf q_Z) T_Z a_Z)
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum T_Z b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (a_Z + b_Z) (ZT.ofNat zero)) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (bounded_of_under_and_recip_nonpos q_G T_G _ _ a_G b_G hTG hVG hqG hinvG hsumG)
    (bounded_of_under_and_recip_nonpos q_Z T_Z _ _ a_Z b_Z hTZ hVZ hqZ hinvZ hsumZ)

/-- 13. Direct `logBound` on `a.withConstantScalars q_G q_Z` from pure logarithmic bounds. -/
theorem direct_logSign_log (a : CorrectedGramData n)
    (q_G q_Z r P D T_G T_Z : PTm n) (a_G b_G a_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hTG : Δ ⊢[PRAAx] le one T_G)
    (hqG : Δ ⊢[PRAAx] under (zabs (numeratorOf q_G)) (denominatorOf q_G) T_G a_G)
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum T_G b_G)
    (hsumG : Δ ⊢[PRAAx] zle (a_G + b_G) (ZT.ofNat zero))
    (hTZ : Δ ⊢[PRAAx] le one T_Z)
    (hqZ : Δ ⊢[PRAAx] under (zabs (numeratorOf q_Z)) (denominatorOf q_Z) T_Z a_Z)
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum T_Z b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (a_Z + b_Z) (ZT.ofNat zero)) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    (bounded_of_under_and_recip_nonpos q_G T_G _ _ a_G b_G hTG hVG hqG hinvG hsumG)
    (bounded_of_under_and_recip_nonpos q_Z T_Z _ _ a_Z b_Z hTZ hVZ hqZ hinvZ hsumZ)

/-- 14. Direct `norms` on `a.withConstantScalars q_G q_Z` from cancelled logarithmic comparisons. -/
theorem direct_cancelledLog_norms (a : CorrectedGramData n)
    (q_G q_Z r D A_G B_G C_G D_G T_G X_G A_Z B_Z C_Z D_Z T_Z X_Z : PTm n)
    (c_G r_G s_G b_G c_Z r_Z s_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hTG : Δ ⊢[PRAAx] le one T_G)
    (hcmpG : Δ ⊢[PRAAx] le (zabs (numeratorOf q_G) * (B_G * C_G))
      (denominatorOf q_G * (pw two X_G * (A_G * D_G))))
    (htopG : Δ ⊢[PRAAx] under A_G B_G T_G (c_G + r_G))
    (hbotG : Δ ⊢[PRAAx] under D_G C_G T_G (s_G - c_G))
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum T_G b_G)
    (hfitG : Δ ⊢[PRAAx] zle (ZT.ofNat (X_G * T_G) + r_G + s_G) (-b_G))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z) (hTZ : Δ ⊢[PRAAx] le one T_Z)
    (hcmpZ : Δ ⊢[PRAAx] le (zabs (numeratorOf q_Z) * (B_Z * C_Z))
      (denominatorOf q_Z * (pw two X_Z * (A_Z * D_Z))))
    (htopZ : Δ ⊢[PRAAx] under A_Z B_Z T_Z (c_Z + r_Z))
    (hbotZ : Δ ⊢[PRAAx] under D_Z C_Z T_Z (s_Z - c_Z))
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum T_Z b_Z)
    (hfitZ : Δ ⊢[PRAAx] zle (ZT.ofNat (X_Z * T_Z) + r_Z + s_Z) (-b_Z)) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (bounded_of_cancelled_comparison q_G A_G B_G C_G D_G T_G X_G _ _ c_G r_G s_G b_G
      hTG hqG_nz hcmpG htopG hbotG hVG hinvG hfitG)
    (bounded_of_cancelled_comparison q_Z A_Z B_Z C_Z D_Z T_Z X_Z _ _ c_Z r_Z s_Z b_Z
      hTZ hqZ_nz hcmpZ htopZ hbotZ hVZ hinvZ hfitZ)

/-- 15. Direct `logBound` on `a.withConstantScalars q_G q_Z` from cancelled logarithmic comparisons. -/
theorem direct_cancelledLog_log (a : CorrectedGramData n)
    (q_G q_Z r P D A_G B_G C_G D_G T_G X_G A_Z B_Z C_Z D_Z T_Z X_Z : PTm n)
    (c_G r_G s_G b_G c_Z r_Z s_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hTG : Δ ⊢[PRAAx] le one T_G)
    (hcmpG : Δ ⊢[PRAAx] le (zabs (numeratorOf q_G) * (B_G * C_G))
      (denominatorOf q_G * (pw two X_G * (A_G * D_G))))
    (htopG : Δ ⊢[PRAAx] under A_G B_G T_G (c_G + r_G))
    (hbotG : Δ ⊢[PRAAx] under D_G C_G T_G (s_G - c_G))
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum T_G b_G)
    (hfitG : Δ ⊢[PRAAx] zle (ZT.ofNat (X_G * T_G) + r_G + s_G) (-b_G))
    (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z) (hTZ : Δ ⊢[PRAAx] le one T_Z)
    (hcmpZ : Δ ⊢[PRAAx] le (zabs (numeratorOf q_Z) * (B_Z * C_Z))
      (denominatorOf q_Z * (pw two X_Z * (A_Z * D_Z))))
    (htopZ : Δ ⊢[PRAAx] under A_Z B_Z T_Z (c_Z + r_Z))
    (hbotZ : Δ ⊢[PRAAx] under D_Z C_Z T_Z (s_Z - c_Z))
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum T_Z b_Z)
    (hfitZ : Δ ⊢[PRAAx] zle (ZT.ofNat (X_Z * T_Z) + r_Z + s_Z) (-b_Z)) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    (bounded_of_cancelled_comparison q_G A_G B_G C_G D_G T_G X_G _ _ c_G r_G s_G b_G
      hTG hqG_nz hcmpG htopG hbotG hVG hinvG hfitG)
    (bounded_of_cancelled_comparison q_Z A_Z B_Z C_Z D_Z T_Z X_Z _ _ c_Z r_Z s_Z b_Z
      hTZ hqZ_nz hcmpZ htopZ hbotZ hVZ hinvZ hfitZ)

/-- 16. All three factor `norms` for scaled split-buffer tables from pure logarithmic bounds. -/
theorem logSignScaledSplit_norms (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (q_G q_Z r D T_G T_Z : PTm n) (a_G b_G a_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)))
    (hTG : Δ ⊢[PRAAx] le one T_G)
    (hqG : Δ ⊢[PRAAx] under (zabs (numeratorOf q_G)) (denominatorOf q_G) T_G a_G)
    (hinvG : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaDen
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaNum
      T_G b_G)
    (hsumG : Δ ⊢[PRAAx] zle (a_G + b_G) (ZT.ofNat zero))
    (hTZ : Δ ⊢[PRAAx] le one T_Z)
    (hqZ : Δ ⊢[PRAAx] under (zabs (numeratorOf q_Z)) (denominatorOf q_Z) T_Z a_Z)
    (hinvZ : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeDen
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeNum
      T_Z b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (a_Z + b_Z) (ZT.ofNat zero)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G f_aux x N r_t d_out).direct_logSign_norms
    q_G q_Z r D T_G T_Z a_G b_G a_Z b_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hTG hqG hinvG hsumG hTZ hqZ hinvZ hsumZ

/-- 17. All three factor `norms` for binary-addressed tables from pure logarithmic bounds. -/
theorem logSignBinaryAddressed_norms (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G : PTm n)
    (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (q_G q_Z r D T_G T_Z : PTm n) (a_G b_G a_Z b_Z : ZT n)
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
    (hTG : Δ ⊢[PRAAx] le one T_G)
    (hqG : Δ ⊢[PRAAx] under (zabs (numeratorOf q_G)) (denominatorOf q_G) T_G a_G)
    (hinvG : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaDen
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).gammaNum
      T_G b_G)
    (hsumG : Δ ⊢[PRAAx] zle (a_G + b_G) (ZT.ofNat zero))
    (hTZ : Δ ⊢[PRAAx] le one T_Z)
    (hqZ : Δ ⊢[PRAAx] under (zabs (numeratorOf q_Z)) (denominatorOf q_Z) T_Z a_Z)
    (hinvZ : Δ ⊢[PRAAx] under
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeDen
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G f_aux x N r_t d_out).auxiliary r)).volumeNum
      T_Z b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (a_Z + b_Z) (ZT.ofNat zero)) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.logSignScaledSplit_norms B_P B_Q G_aux m_G f_aux x N r_t d_out
    q_G q_Z r D T_G T_Z a_G b_G a_Z b_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hTG hqG hinvG hsumG hTZ hqZ hinvZ hsumZ

#print axioms direct_logSign_norms
#print axioms direct_logSign_log
#print axioms direct_cancelledLog_norms
#print axioms direct_cancelledLog_log
#print axioms logSignScaledSplit_norms
#print axioms logSignBinaryAddressed_norms

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
