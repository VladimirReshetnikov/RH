import IPRADerivations.AnalyticNumberTheory.Riemann.ShortWindowPureFactorialLcmRH
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimorialInterval
import IPRADerivations.Combinatorics.FactorialQuadrupling
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ExcessTailDoubling

/-!
# Single-Pair Short-Window and Doubling `RiemannIPRA.RH` Endpoints

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports).

Combines:
- `PrimorialInterval.pri_add_le_mul_pow` (Wave 36),
- `FactorialQuadrupling.fact_four_mul_{upper,lower}` (Wave 35),
- `ExcessTailDoubling.excessTail_doubling_le_{lower,upper}` (Wave 33), and
- `ShortWindowPureFactorialLcmRH` (Wave 32)

to:
1. Collapse the **4-short-window** `RiemannIPRA.RH` criterion to a **single
   short window `(X, X + H)` and its exact double `(2X, 2X + 2H)`**
   (`X = rhCutoff`, `H = rhRoot`), eliminating both monus windows.
2. Discharge `(4AB)! - 4·(AB)!`, higher prime powers `Q_higher`, and
   `E_tail(2A, 2B) - 4·E_tail(A, B)` in closed form within the `O(√X log² X)`
   RH budget, reducing `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH` to
   two-sided bounds between:
   - `8·(X·(X+H)) + 4·blog(lcmLayersProduct (X·(X+H)) X)`, and
   - `blog(lcmLayersProduct (4·(X·(X+H))) (2X)) + 2·(X+H)·blog(lcmu X) + blog(unweightedExcessBand X (X+H))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowSinglePairAndDoublingRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_le)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu lcmu_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper (pri pri_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialInterval (pri_add_le_mul_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
  (projectedProduct projected_positive primeOnlyProfile higherOnlyProfile excessOnlyProfile
   unweightedExcessBand unweightedExcessBand_pos excessTail_doubling_le_lower
   excessTail_doubling_le_upper)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (blog blog_mono blog_le_of_le_pw le_blog_of_pw_le pw_blog_le lt_blog_all le_one_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
  (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH
  (blog_lcmu_le_blog_pri_add blog_le_of_lt_pw_succ rh_of_large_primorial_blog_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
  (blog_add_le_blog_mul blog_mul_le_blog_add_one blog_pri_le_two_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
  (unitWeight blog_mul_le_blog_pw blog_pw_le_mul_succ_blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH
  (lcmLayersProduct primorialLayers blog_fact_dyadic_sandwich
   unweighted_prime_window_eq_primorial_layers)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.FactorialTailDivisibilityAndHigherPowerDischargeRH
  (excessTail)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPrimorialStraddlingAndExactRH
  (blog_general_prime_window_upper short_window_blog_pri_upper windowRest)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPureFactorialLcmRH
  (one_le_isqrt_of_one_le blog_short_higher_window_le isqrt_short_endpoints_le_two_rhRoot
   blog_succ_short_endpoint_le pureWindowRest)
open LeanProofs.IPRA.Combinatorics.FactorialQuadrupling
  (fact_four_mul_upper fact_four_mul_lower)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_of_pos' {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl one) h.eqSymm (Common.one_le_succ (pred a))

private theorem fact_one_le (D : PTm n) : Γ ⊢[PRAAx] le one (fact D) :=
  one_le_of_pos' (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos D)

private theorem monus_add_eq (X H : PTm n) :
    Γ ⊢[PRAAx] monus (X + H) X ≐ H :=
  add_monus' H X

private theorem isqrt_mono_local {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (isqrt a) (isqrt b) := by
  ipra_cases (lt_or_le (isqrt b) (isqrt a)) as [hgt, hle]
  · let Γ' : List (Fm PTm n) := lt (isqrt b) (isqrt a) :: Γ
    have hs : Γ' ⊢[PRAAx] le (succ (isqrt b)) (isqrt a) := hgt
    have hsq : Γ' ⊢[PRAAx] le (succ (isqrt b) * succ (isqrt b)) (isqrt a * isqrt a) :=
      Common.mul_le_mul hs hs
    have hlt : Γ' ⊢[PRAAx] lt b (succ (isqrt b) * succ (isqrt b)) :=
      lt_congr (.eqRefl b)
        (congrMul (succ_eq_add_one (Γ := Γ') (isqrt b)) (succ_eq_add_one (Γ := Γ') (isqrt b))).eqSymm
        (lt_isqrt_succ_sq (Γ := Γ') b)
    exact lt_irrefl b _ (lt_of_lt_of_le hlt (le_trans hsq (le_trans (isqrt_le (Γ := Γ') a) h.wk)))
  · exact hle

-- ============================================================================
-- Section 1: Product binary-logarithm helpers
-- ============================================================================

/-- `blog x + blog y ≤ blog (x * y)` for `1 ≤ x, y`. -/
theorem blog_add_blog_le_blog_mul {x y : PTm n}
    (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le (blog x + blog y) (blog (x * y)) :=
  blog_add_le_blog_mul hx hy

/-- `4 · blog x ≤ blog (x^4)` for `1 ≤ x`. -/
theorem four_mul_blog_le_blog_pw_four {x : PTm n} (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (num 4 * blog x) (blog (pw x (num 4))) :=
  blog_mul_le_blog_pw hx

/-- `blog (x^4) ≤ 4 · blog x + 3` for all `x`. -/
theorem blog_pw_four_le (x : PTm n) :
    Γ ⊢[PRAAx] le (blog (pw x (num 4))) (num 4 * blog x + num 3) := by
  have hp4 : Γ ⊢[PRAAx] pw x (num 4) ≐ (x * x) * (x * x) :=
    (pw_succ x (num 3)).eqTrans
      ((congrMul
        ((pw_succ x two).eqTrans
          (congrMul ((pw_succ x one).eqTrans (congrMul (pw_one x) (.eqRefl x))) (.eqRefl x)))
        (.eqRefl x)).eqTrans (by ipra_ring))
  have h1 := blog_mul_le_blog_add_one (Γ := Γ) (x * x) (x * x)
  have h2 := blog_mul_le_blog_add_one (Γ := Γ) x x
  have h3 := Common.add_le_add h2 h2
  have h4 := add_le_add_right one h3
  exact le_congr (congrAp1 PacketLanguage.logCode hp4).eqSymm (by ipra_ring) (le_trans h1 h4)

/-- `blog (2^k) = k` for all `k`. -/
theorem blog_pw_two_eq (k : PTm n) :
    Γ ⊢[PRAAx] blog (pw two k) ≐ k := by
  have hlo : Γ ⊢[PRAAx] le k (blog (pw two k)) :=
    le_blog_of_pw_le (le_refl (pw two k))
  have hpos : Γ ⊢[PRAAx] le one (pw two k) := pw_one_le le_one_two k
  have hsum : Γ ⊢[PRAAx] le (pw two k + one) (pw two k + pw two k) :=
    add_le_add_left (pw two k) hpos
  have hlt : Γ ⊢[PRAAx] lt (pw two k) (pw two (succ k)) :=
    le_congr (succ_eq_add_one (pw two k)).eqSymm
      ((pw_succ two k).eqTrans (by ipra_ring)).eqSymm hsum
  have hhi : Γ ⊢[PRAAx] le (blog (pw two k)) k :=
    blog_le_of_lt_pw_succ hlt
  exact le_antisymm hhi hlo

-- ============================================================================
-- Section 2: Single-pair short-window prime product criterion
-- ============================================================================

/-- `blog (pri (A + W)) ≤ blog (pri A) + W · succ (blog (A + W)) + 1` for all `A, W`. -/
theorem blog_pri_add_le (A W : PTm n) :
    Γ ⊢[PRAAx] le (blog (pri (A + W))) (blog (pri A) + W * succ (blog (A + W)) + one) := by
  have h1 := blog_mono (pri_add_le_mul_pow (Γ := Γ) A W)
  have h2 := blog_mul_le_blog_add_one (Γ := Γ) (pri A) (pw (A + W) W)
  have h3 : Γ ⊢[PRAAx] le (blog (pw (A + W) W)) (W * succ (blog (A + W))) := by
    ipra_cases (zero_or_succ W) as [hz, hs]
    · let Γ' : List (Fm PTm n) := (W ≐ zero) :: Γ
      have hp0 : Γ' ⊢[PRAAx] pw (A + W) W ≐ one :=
        (congrPw (.eqRefl (A + W)) hz).eqTrans (pw_zero _)
      have hlt2 : Γ' ⊢[PRAAx] lt one (pw (num 2) (succ zero)) :=
        lt_congr (.eqRefl one) (pw_one (num 2)).eqSymm (le_refl (num 2))
      have hb1 : Γ' ⊢[PRAAx] le (blog (one : PTm n)) zero :=
        blog_le_of_lt_pw_succ hlt2
      exact le_trans (le_congr (congrAp1 PacketLanguage.logCode hp0).eqSymm (.eqRefl _) hb1)
        (zero_le _)
    · have hw1 : _ ⊢[PRAAx] le one W :=
        le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _)
      exact blog_pw_le_mul_succ_blog hw1
  have h4 := add_le_add_right one (add_le_add_left (blog (pri A)) h3)
  exact le_trans (le_trans h1 h2) h4

/-- Right-shifted short-window upper bound:
for `1 ≤ A` and `1 ≤ W`,
`blog Q_prime(A, A + W) ≤ W · (blog (pri A) + W · succ (blog (A + W)) + 2)`. -/
theorem short_window_blog_pri_right_upper (A W : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile A (A + W) zero))
      (W * (blog (pri A) + W * succ (blog (A + W)) + num 2)) := by
  have hwid := monus_add_eq (Γ := Γ) A W
  have hw' : Γ ⊢[PRAAx] le one (monus (A + W) A) := le_congr (.eqRefl one) hwid.eqSymm hw
  have h1 : Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile A (A + W) zero))
      (W * succ (blog (pri (A + W)))) :=
    le_congr (.eqRefl _) (congrMul hwid (.eqRefl _))
      (blog_general_prime_window_upper A (A + W) ha hw')
  have h2 : Γ ⊢[PRAAx] le (succ (blog (pri (A + W))))
      (blog (pri A) + W * succ (blog (A + W)) + num 2) :=
    le_congr (succ_eq_add_one _).eqSymm (by ipra_ring)
      (add_le_add_right one (blog_pri_add_le A W))
  exact le_trans h1 (mul_le_mul_left W h2)

/-- **Single-pair short-window prime `RiemannIPRA.RH` endpoint**:
collapses the 4-short-window criterion to the single pair `(X, X + H)` and
`(2X, 2X + 2H)` (`X = rhCutoff`, `H = rhRoot`), leaving budget `63,987`. -/
theorem rh_of_single_short_prime_window_pair
    (P_fwd P_bwd : PTm 1)
    (hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (projectedProduct unitWeight primeOnlyProfile
            (num 2 * rhCutoff) (num 2 * rhCutoff + num 2 * rhRoot) zero))
         (num 4 * blog (projectedProduct unitWeight primeOnlyProfile
            rhCutoff (rhCutoff + rhRoot) zero) +
          num 2 * rhRoot * P_fwd))
    (hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 4 * blog (projectedProduct unitWeight primeOnlyProfile
            rhCutoff (rhCutoff + rhRoot) zero))
         (blog (projectedProduct unitWeight primeOnlyProfile
            (num 2 * rhCutoff) (num 2 * rhCutoff + num 2 * rhRoot) zero) +
          num 2 * rhRoot * P_bwd))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le P_fwd
         (rhRoot * (num 63987 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le P_bwd
         (rhRoot * (num 63987 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let H : PTm 1 := rhRoot
  let Y : PTm 1 := num 2 * rhCutoff
  let K : PTm 1 := num 2 * rhRoot
  let L : PTm 1 := num 1 + blog Y
  have hH1 : Δ ⊢[PRAAx] le one H :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hH4 : Δ ⊢[PRAAx] le (num 4) H :=
    le_trans (by ipra_le 510996) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hK1 : Δ ⊢[PRAAx] le one K := by ipra_le [K] sl hH1 + 𝔞 H
  have hX1 : Δ ⊢[PRAAx] le one X := by ipra_le [X] 𝔞 (var 0) + 99
  have hY1 : Δ ⊢[PRAAx] le one Y :=
    le_trans hX1 (by dsimp only [X, Y]; ipra_le 𝔞 rhCutoff)
  have hL1 : Δ ⊢[PRAAx] le one L := le_add_right one (blog Y)
  have hLL : Δ ⊢[PRAAx] le L (L * L) :=
    le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hL1)
  have hsucc_end : Δ ⊢[PRAAx] le (succ (blog (Y + K))) (num 2 * L) :=
    blog_succ_short_endpoint_le
  have h4_le_HL2 : Δ ⊢[PRAAx] le (num 4) (H * (L * L)) :=
    le_trans hH4 (le_congr (Common.mul_one_right H) (.eqRefl _)
      (mul_le_mul_left H (le_trans hL1 hLL)))
  have herr_5 : Δ ⊢[PRAAx] le (K * succ (blog (Y + K)) + num 4) (H * (num 5 * (L * L))) := by
    have ht1 : Δ ⊢[PRAAx] le (K * succ (blog (Y + K))) (H * (num 4 * (L * L))) :=
      le_trans (mul_le_mul_left K hsucc_end)
        (le_congr (by dsimp only [K]; ipra_ring) (by ipra_ring)
          (mul_le_mul_left (num 4 * H) hLL))
    exact le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add ht1 h4_le_HL2)
  have hlo_2X := short_window_blog_pri_upper (Γ := Δ) Y K hY1
  have hhi_X := short_window_blog_pri_right_upper (Γ := Δ) X H hX1 hH1
  have hlo_X := short_window_blog_pri_upper (Γ := Δ) X H hX1
  have hhi_2X := short_window_blog_pri_right_upper (Γ := Δ) Y K hY1 hK1
  have hfwd_sc : Δ ⊢[PRAAx]
      le (K * blog (pri Y))
         (K * ((blog (pri X) + blog (pri X)) + (P_fwd + H * (num 5 * (L * L))))) := by
    have ht := le_trans (le_trans hlo_2X hfwd)
      (add_le_add_right (K * P_fwd) (mul_le_mul_left (num 4) hhi_X))
    have hX_le_Y : Δ ⊢[PRAAx] le (X + H) (Y + K) := by
      dsimp only [X, Y, H, K]
      ipra_le 𝔞 rhCutoff + 𝔞 rhRoot
    have hs1 : Δ ⊢[PRAAx] le (K * succ (blog (X + H)) + num 4) (H * (num 5 * (L * L))) :=
      le_trans (add_le_add_right (num 4)
        (mul_le_mul_left K (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
          (add_le_add_right one (blog_mono hX_le_Y))))) herr_5
    have hshift : Δ ⊢[PRAAx]
        le (num 4 * (H * (blog (pri X) + H * succ (blog (X + H)) + num 2)) + K * P_fwd)
           (K * ((blog (pri X) + blog (pri X)) + (P_fwd + H * (num 5 * (L * L))))) :=
      le_congr (by dsimp only [K]; ipra_ring) (by dsimp only [K]; ipra_ring)
        (mul_le_mul_left K (add_le_add_left (blog (pri X) + blog (pri X) + P_fwd) hs1))
    exact le_trans ht hshift
  have hfwd_final : Δ ⊢[PRAAx]
      le (blog (pri Y))
         (blog (pri X) + blog (pri X) + H * (num 63992 * (L * L))) :=
    le_trans (Common.mul_cancel_le hK1 hfwd_sc)
      (add_le_add_left _ (le_congr (.eqRefl _) (by dsimp only [H, L, Y]; ipra_ring)
        (Common.add_le_add hbud_fwd (le_refl (H * (num 5 * (L * L)))))))
  have hbwd_sc : Δ ⊢[PRAAx]
      le (K * (blog (pri X) + blog (pri X)))
         (K * (blog (pri Y) + (P_bwd + H * (num 5 * (L * L))))) := by
    have ht1 : Δ ⊢[PRAAx]
        le (K * (blog (pri X) + blog (pri X)))
           (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X (X + H) zero)) :=
      le_congr (by dsimp only [K]; ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) hlo_X)
    have ht := le_trans (le_trans ht1 hbwd) (add_le_add_right (K * P_bwd) hhi_2X)
    have h24 : Δ ⊢[PRAAx] le (K * succ (blog (Y + K)) + num 2) (H * (num 5 * (L * L))) :=
      le_trans (add_le_add_left (K * succ (blog (Y + K))) (by ipra_le 2)) herr_5
    have hshift : Δ ⊢[PRAAx]
        le (K * (blog (pri Y) + K * succ (blog (Y + K)) + num 2) + K * P_bwd)
           (K * (blog (pri Y) + (P_bwd + H * (num 5 * (L * L))))) :=
      le_congr (by dsimp only [K]; ipra_ring) (by dsimp only [K]; ipra_ring)
        (mul_le_mul_left K (add_le_add_left (blog (pri Y) + P_bwd) h24))
    exact le_trans ht hshift
  have hbwd_final : Δ ⊢[PRAAx]
      le (blog (pri X) + blog (pri X))
         (blog (pri Y) + H * (num 63992 * (L * L))) :=
    le_trans (Common.mul_cancel_le hK1 hbwd_sc)
      (add_le_add_left _ (le_congr (.eqRefl _) (by dsimp only [H, L, Y]; ipra_ring)
        (Common.add_le_add hbud_bwd (le_refl (H * (num 5 * (L * L)))))))
  exact rh_of_large_primorial_blog_bounds (absd_le hfwd_final hbwd_final)

-- ============================================================================
-- Section 3: Closed-form (4D)! and excessTail(2A, 2B) blog sandwiches
-- ============================================================================

/-- `blog ((4D)!) ≤ 4 · blog (D!) + 8D + 4` for all `D`. -/
theorem blog_fact_four_mul_upper (D : PTm n) :
    Γ ⊢[PRAAx] le (blog (fact (num 4 * D))) (num 4 * blog (fact D) + num 8 * D + num 4) := by
  have h1 := blog_mono (fact_four_mul_upper (Γ := Γ) D)
  have h2 := blog_mul_le_blog_add_one (Γ := Γ) (pw (fact D) (num 4)) (pw two (num 8 * D))
  have h3 := blog_pw_four_le (Γ := Γ) (fact D)
  have h4 := blog_pw_two_eq (Γ := Γ) (num 8 * D)
  have h5 := add_le_add_right one
    (Common.add_le_add h3 (le_congr (.eqRefl _) h4 (le_refl (blog (pw two (num 8 * D))))))
  exact le_trans (le_trans h1 h2) (le_congr (.eqRefl _) (by ipra_ring) h5)

/-- `4 · blog (D!) + 8D ≤ blog ((4D)!) + 3 · blog (succ (4D)) + 3` for all `D`. -/
theorem blog_fact_four_mul_lower (D : PTm n) :
    Γ ⊢[PRAAx] le (num 4 * blog (fact D) + num 8 * D)
      (blog (fact (num 4 * D)) + num 3 * blog (succ (num 4 * D)) + num 3) := by
  let S : PTm n := succ (num 4 * D)
  have h2_le_4 : Γ ⊢[PRAAx] le (succ (two * D)) S := by
    dsimp only [S]
    ipra_le sl (le_add_right (two * D) (two * D))
  have hC_le : Γ ⊢[PRAAx] le (succ (two * D) * succ (two * D) * S) (S * S * S) :=
    Common.mul_le_mul (Common.mul_le_mul h2_le_4 h2_le_4) (le_refl S)
  have hlow : Γ ⊢[PRAAx]
      le (pw (fact D) (num 4) * pw two (num 8 * D))
         ((S * S * S) * fact (num 4 * D)) :=
    le_trans (fact_four_mul_lower (Γ := Γ) D) (mul_le_mul_right _ hC_le)
  have hLHS : Γ ⊢[PRAAx]
      le (num 4 * blog (fact D) + num 8 * D)
         (blog (pw (fact D) (num 4) * pw two (num 8 * D))) := by
    have hD1 : Γ ⊢[PRAAx] le one (pw (fact D) (num 4)) := pw_one_le (fact_one_le D) (num 4)
    have h81 : Γ ⊢[PRAAx] le one (pw two (num 8 * D)) := pw_one_le le_one_two (num 8 * D)
    have hp := blog_add_blog_le_blog_mul (Γ := Γ) hD1 h81
    have h4 := four_mul_blog_le_blog_pw_four (Γ := Γ) (fact_one_le (Γ := Γ) D)
    have h8 := blog_pw_two_eq (Γ := Γ) (num 8 * D)
    exact le_trans (Common.add_le_add h4 (le_congr h8 (.eqRefl _) (le_refl _))) hp
  have hRHS1 := blog_mul_le_blog_add_one (Γ := Γ) (S * S * S) (fact (num 4 * D))
  have hRHS2 := blog_mul_le_blog_add_one (Γ := Γ) (S * S) S
  have hRHS3 := blog_mul_le_blog_add_one (Γ := Γ) S S
  have hSSS : Γ ⊢[PRAAx] le (blog (S * S * S)) (num 3 * blog S + num 2) :=
    le_trans hRHS2 (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right one (add_le_add_right (blog S) hRHS3)))
  have hRHS : Γ ⊢[PRAAx]
      le (blog ((S * S * S) * fact (num 4 * D)))
         (blog (fact (num 4 * D)) + num 3 * blog S + num 3) :=
    le_trans hRHS1 (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right one (add_le_add_right (blog (fact (num 4 * D))) hSSS)))
  exact le_trans (le_trans hLHS (blog_mono hlow)) hRHS

/-- `4·blog(E(A,B)) + 2B·blog(lcmu A) + blog(unweightedExcessBand A B) ≤ blog(E(2A, 2B))`
for all `A ≤ B`. -/
theorem blog_excessTail_doubling_lower {A B : PTm n} (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le
      (num 4 * blog (excessTail A B) + num 2 * B * blog (lcmu A) +
        blog (unweightedExcessBand A B))
      (blog (excessTail (two * A) (two * B))) := by
  have hE1 : Γ ⊢[PRAAx] le one (excessTail A B) :=
    projected_positive unitWeight excessOnlyProfile A B zero
  have hL1 : Γ ⊢[PRAAx] le one (lcmu A) := one_le_of_pos' (lcmu_pos A)
  have hB1 : Γ ⊢[PRAAx] le one (unweightedExcessBand A B) :=
    one_le_of_pos' (unweightedExcessBand_pos A B)
  have hP1 : Γ ⊢[PRAAx] le one (pw (excessTail A B) (num 4)) := pw_one_le hE1 (num 4)
  have hQ1 : Γ ⊢[PRAAx] le one (pw (lcmu A) (two * B)) := pw_one_le hL1 (two * B)
  have hPQ1 : Γ ⊢[PRAAx] le one (pw (excessTail A B) (num 4) * pw (lcmu A) (two * B)) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hP1 hQ1)
  have hm1 := blog_add_blog_le_blog_mul hPQ1 hB1
  have hm2 := blog_add_blog_le_blog_mul hP1 hQ1
  have hp4 := four_mul_blog_le_blog_pw_four hE1
  have hpL : Γ ⊢[PRAAx] le (num 2 * B * blog (lcmu A)) (blog (pw (lcmu A) (two * B))) :=
    blog_mul_le_blog_pw hL1
  have hstep := le_trans (add_le_add_right (blog (unweightedExcessBand A B))
    (le_trans (Common.add_le_add hp4 hpL) hm2)) hm1
  exact le_trans hstep (blog_mono (excessTail_doubling_le_lower A B hab))

/-- `blog(E(2A, 2B)) ≤ 4·blog(E(A,B)) + (2B+3)·succ(blog(lcmu A)) + blog(unweightedExcessBand A B) + 5`
for all `A ≤ B`. -/
theorem blog_excessTail_doubling_upper {A B : PTm n} (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le
      (blog (excessTail (two * A) (two * B)))
      (num 4 * blog (excessTail A B) + (num 2 * B + num 3) * succ (blog (lcmu A)) +
        blog (unweightedExcessBand A B) + num 5) := by
  have h1 := blog_mono (excessTail_doubling_le_upper A B hab)
  have h2 := blog_mul_le_blog_add_one (Γ := Γ)
    (pw (excessTail A B) (num 4) * pw (lcmu A) (two * B + num 3))
    (unweightedExcessBand A B)
  have h3 := blog_mul_le_blog_add_one (Γ := Γ)
    (pw (excessTail A B) (num 4))
    (pw (lcmu A) (two * B + num 3))
  have h4 := blog_pw_four_le (Γ := Γ) (excessTail A B)
  have hexp1 : Γ ⊢[PRAAx] le one (two * B + num 3) := by ipra_le 𝔞 (two * B) + 2
  have h5 : Γ ⊢[PRAAx] le (blog (pw (lcmu A) (two * B + num 3)))
      ((two * B + num 3) * succ (blog (lcmu A))) :=
    blog_pw_le_mul_succ_blog hexp1
  have hmid := add_le_add_right one (Common.add_le_add h4 h5)
  have htot := add_le_add_right one (add_le_add_right (blog (unweightedExcessBand A B))
    (le_trans h3 hmid))
  exact le_trans (le_trans h1 h2) (le_congr (.eqRefl _) (by ipra_ring) htot)

-- ============================================================================
-- Section 4: Final single-pair LCM-layers + excess-band RiemannIPRA.RH endpoint
-- ============================================================================

/-- **Single-Pair LCM-Layers + Excess-Band `RiemannIPRA.RH` Endpoint**:
eliminates all four `higherOnlyProfile` terms, both monus windows, `(4D)! - 4·D!`,
and `E_tail(2X, 2X+2H) - 4·E_tail(X, X+H)` simultaneously in closed form!
Leaves budget `63,977` on `hfwd` and `63,972` on `hbwd`. -/
theorem rh_of_single_short_lcm_and_excess_band_bounds
    (P_fwd P_bwd : PTm 1)
    (hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      let X := rhCutoff
      let H := rhRoot
      let B := X + H
      let D := X * B
      le (num 8 * D + num 4 * blog (lcmLayersProduct D X))
         (blog (lcmLayersProduct (num 4 * D) (num 2 * X)) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B) +
          num 2 * H * P_fwd))
    (hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      let X := rhCutoff
      let H := rhRoot
      let B := X + H
      let D := X * B
      le (blog (lcmLayersProduct (num 4 * D) (num 2 * X)) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B))
         (num 8 * D + num 4 * blog (lcmLayersProduct D X) +
          num 2 * H * P_bwd))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le P_fwd
         (rhRoot * (num 63977 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le P_bwd
         (rhRoot * (num 63972 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let H : PTm 1 := rhRoot
  let Y : PTm 1 := num 2 * rhCutoff
  let K : PTm 1 := num 2 * rhRoot
  let B : PTm 1 := X + H
  let B2 : PTm 1 := Y + K
  let D : PTm 1 := X * B
  let L : PTm 1 := num 1 + blog Y
  have hH1 : Δ ⊢[PRAAx] le one H :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hH15 : Δ ⊢[PRAAx] le (num 15) H :=
    le_trans (by ipra_le 510985) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hK1 : Δ ⊢[PRAAx] le one K := by ipra_le [K] sl hH1 + 𝔞 H
  have hX1 : Δ ⊢[PRAAx] le one X := by ipra_le [X] 𝔞 (var 0) + 99
  have hY1 : Δ ⊢[PRAAx] le one Y :=
    le_trans hX1 (by dsimp only [X, Y]; ipra_le 𝔞 rhCutoff)
  have hL1 : Δ ⊢[PRAAx] le one L := le_add_right one (blog Y)
  have hL2 : Δ ⊢[PRAAx] le L (L * L) :=
    le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hL1)
  have h1_le_LL : Δ ⊢[PRAAx] le one (L * L) := le_trans hL1 hL2
  have hB_le_B2 : Δ ⊢[PRAAx] le B B2 := by
    dsimp only [B, B2, X, Y, H, K]
    ipra_le 𝔞 rhCutoff + 𝔞 rhRoot
  have h4D_eq : Δ ⊢[PRAAx] Y * B2 ≐ num 4 * D := by
    dsimp only [X, H, Y, K, B, B2, D]
    ipra_ring
  have h2B_eq : Δ ⊢[PRAAx] num 2 * B ≐ B2 := by
    dsimp only [X, H, Y, K, B, B2]
    ipra_ring
  have h2X_eq : Δ ⊢[PRAAx] two * X ≐ Y := by dsimp only [X, Y]; ipra_ring
  have hsucc_B2 : Δ ⊢[PRAAx] le (succ (blog B2)) (num 2 * L) := blog_succ_short_endpoint_le
  have hsucc_B : Δ ⊢[PRAAx] le (succ (blog B)) (num 2 * L) :=
    le_trans (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
      (add_le_add_right one (blog_mono hB_le_B2))) hsucc_B2
  have hisq_B2 : Δ ⊢[PRAAx] le (isqrt B2) (num 2 * H) := isqrt_short_endpoints_le_two_rhRoot
  have hisq_B : Δ ⊢[PRAAx] le (isqrt B) (num 2 * H) := le_trans (isqrt_mono_local hB_le_B2) hisq_B2
  -- Higher-power bounds at (X, B) and (Y, B2)
  have hH_X : Δ ⊢[PRAAx] le (num 4 * blog (projectedProduct unitWeight higherOnlyProfile X B zero))
      (K * (num 8 * H * (L * L))) := by
    have hwid := monus_add_eq (Γ := Δ) X H
    have hw1 : Δ ⊢[PRAAx] le one (monus B X) := le_congr (.eqRefl one) hwid.eqSymm hH1
    have hraw := blog_short_higher_window_le X B hX1 (le_add_right X H) hw1
    have h1 := le_congr (.eqRefl _) (congrMul hwid (.eqRefl _)) hraw
    have h2 : Δ ⊢[PRAAx] le (isqrt B * succ (blog B)) (num 2 * H * (num 2 * L)) :=
      Common.mul_le_mul hisq_B hsucc_B
    have h3 := mul_le_mul_left (num 4 * H) h2
    have h4 := le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 4) h1)) h3
    exact le_trans h4 (le_congr (by ipra_ring) (by dsimp only [K, H]; ipra_ring)
      (mul_le_mul_left (num 16 * H * H) hL2))
  have hH_2X : Δ ⊢[PRAAx] le (blog (projectedProduct unitWeight higherOnlyProfile Y B2 zero))
      (K * (num 4 * H * (L * L))) := by
    have hwid := monus_add_eq (Γ := Δ) Y K
    have hw1 : Δ ⊢[PRAAx] le one (monus B2 Y) := le_congr (.eqRefl one) hwid.eqSymm hK1
    have hraw := blog_short_higher_window_le Y B2 hY1 (le_add_right Y K) hw1
    have h1 := le_congr (.eqRefl _) (congrMul hwid (.eqRefl _)) hraw
    have h2 : Δ ⊢[PRAAx] le (isqrt B2 * succ (blog B2)) (num 2 * H * (num 2 * L)) :=
      Common.mul_le_mul hisq_B2 hsucc_B2
    have h3 := le_trans h1 (mul_le_mul_left K h2)
    exact le_trans h3 (le_congr (by dsimp only [K]; ipra_ring) (by dsimp only [K]; ipra_ring)
      (mul_le_mul_left (num 8 * H * H) hL2))
  -- Sandwich helpers at (X, B) and (Y, B2)
  have hwin_lo (A C : PTm 1) (ha : Δ ⊢[PRAAx] le one A) (hac : Δ ⊢[PRAAx] le A C) :
      Δ ⊢[PRAAx] le (blog (projectedProduct unitWeight primeOnlyProfile A C zero) + windowRest A C)
        (blog (fact (A * C))) := by
    have hs := (blog_fact_dyadic_sandwich (Γ := Δ) A C ha hac).andE₁
    have hp := congrAp1 PacketLanguage.logCode (unweighted_prime_window_eq_primorial_layers A C ha hac)
    exact le_congr ((congrAdd hp (.eqRefl _)).eqTrans (by dsimp only [windowRest]; ipra_ring)).eqSymm
      (.eqRefl _) hs
  have hwin_hi (A C : PTm 1) (ha : Δ ⊢[PRAAx] le one A) (hac : Δ ⊢[PRAAx] le A C) :
      Δ ⊢[PRAAx] le (blog (fact (A * C)))
        (blog (projectedProduct unitWeight primeOnlyProfile A C zero) + windowRest A C + num 3) := by
    have hs := (blog_fact_dyadic_sandwich (Γ := Δ) A C ha hac).andE₂
    have hp := congrAp1 PacketLanguage.logCode (unweighted_prime_window_eq_primorial_layers A C ha hac)
    exact le_trans hs
      (le_congr (.eqRefl _)
        ((congrAdd (congrAdd hp (.eqRefl _)) (.eqRefl _)).eqTrans
          (by dsimp only [windowRest]; ipra_ring)).eqSymm (le_refl _))
  -- Pure residual error bounds
  have hsq_eq : Δ ⊢[PRAAx] (H + one) * (H + one) ≐ H * H + num 2 * H + one := by ipra_ring
  have hX_lt_sq : Δ ⊢[PRAAx] le X (H * H + num 2 * H + one) :=
    le_of_lt (lt_congr (.eqRefl X) hsq_eq (lt_isqrt_succ_sq (Γ := Δ) X))
  have h12_le_K : Δ ⊢[PRAAx] le (num 12) (K * (H * (L * L))) := by
    have h1 : Δ ⊢[PRAAx] le (num 12) K :=
      le_trans (show Δ ⊢[PRAAx] le (num 12) (num 2 * num 15) from by ipra_le 18)
        (mul_le_mul_left (num 2) hH15)
    exact le_trans h1 (le_congr (Common.mul_one_right K) (.eqRefl _)
      (mul_le_mul_left K (le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hH1 h1_le_LL))))
  have h3_le_K : Δ ⊢[PRAAx] le (num 3) (K * (H * (L * L))) := le_trans (by ipra_le 9) h12_le_K
  have h4_le_K : Δ ⊢[PRAAx] le (num 4) (K * (H * (L * L))) := le_trans (by ipra_le 8) h12_le_K
  -- Backward error bounds for fact4 lower + excessTail upper
  have hfact4_err : Δ ⊢[PRAAx] le (num 3 * blog (succ (num 4 * D)) + num 3) (K * (H * (L * L))) := by
    have hB_le_Y : Δ ⊢[PRAAx] le B Y :=
      le_congr (.eqRefl B) (by dsimp only [X, Y]; ipra_ring)
        (add_le_add_left X (le_of_lt
          (show Δ ⊢[PRAAx] lt H X from ShortWindowPrimorialStraddlingAndExactRH.rhRoot_lt_rhCutoff)))
    have h4D_le : Δ ⊢[PRAAx] le (succ (num 4 * D)) (num 4 * (Y * Y)) := by
      have hD_le : Δ ⊢[PRAAx] le D (X * Y) := mul_le_mul_left X hB_le_Y
      have h4XY : Δ ⊢[PRAAx] le (num 4 * D) (num 2 * (Y * Y)) :=
        le_congr (.eqRefl _) (by dsimp only [X, Y]; ipra_ring) (mul_le_mul_left (num 4) hD_le)
      have h1_le_YY : Δ ⊢[PRAAx] le one (Y * Y) :=
        le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hY1 hY1)
      have hstep : Δ ⊢[PRAAx] le (num 2 * (Y * Y) + one) (num 4 * (Y * Y)) := by
        ipra_le sl h1_le_YY + 𝔞 (Y * Y)
      exact le_trans (le_congr (succ_eq_add_one _).eqSymm (.eqRefl _) (add_le_add_right one h4XY)) hstep
    have hblog_4D : Δ ⊢[PRAAx] le (blog (succ (num 4 * D))) (num 4 * L) := by
      have h1 := blog_mono h4D_le
      have h2 := blog_mul_le_blog_add_one (Γ := Δ) (num 4) (Y * Y)
      have h3 := blog_mul_le_blog_add_one (Γ := Δ) Y Y
      have hp22 : Δ ⊢[PRAAx] pw (num 2) (num 2) ≐ num 4 :=
        ((pw_succ (num 2) one).eqTrans (congrMul (pw_one (num 2)) (.eqRefl (num 2)))).eqTrans (by ipra_ring)
      have hb4 : Δ ⊢[PRAAx] le (blog (num 4)) (num 2) :=
        blog_le_of_le_pw (le_congr (.eqRefl (num 4)) hp22.eqSymm (le_refl (num 4)))
      have h4 := add_le_add_right one (Common.add_le_add hb4 h3)
      have h5 : Δ ⊢[PRAAx] le (num 2 + (blog Y + blog Y + one) + one) (num 4 * L) := by
        dsimp only [L]
        ipra_le 2 * 𝔞 (blog Y)
      exact le_trans (le_trans h1 h2) (le_trans h4 h5)
    have hlin : Δ ⊢[PRAAx] le (num 3 * blog (succ (num 4 * D)) + num 3) (num 15 * L) := by
      have h1 := add_le_add_right (num 3) (mul_le_mul_left (num 3) hblog_4D)
      exact le_trans h1 (by ipra_le 3 * sl hL1)
    have h15_le : Δ ⊢[PRAAx] le (num 15 * L) (K * (H * (L * L))) := by
      have h1 : Δ ⊢[PRAAx] le (num 15) (K * H) :=
        le_trans hH15 (le_congr (Common.mul_one_right H) (mul_comm H K) (mul_le_mul_left H hK1))
      exact le_trans (mul_le_mul_right L h1)
        (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (K * H) hL2))
    exact le_trans hlin h15_le
  have hexc_err : Δ ⊢[PRAAx] le (num 3 * blog (lcmu X) + num 2 * B + num 8)
      (K * (num 9 * H * (L * L))) := by
    have hlcm1 := blog_lcmu_le_blog_pri_add (Γ := Δ) X
    have hlcm2 := blog_pri_le_two_mul (Γ := Δ) X
    have hlcm : Δ ⊢[PRAAx] le (blog (lcmu X)) (num 2 * X + num 2 * H * blog X) :=
      le_trans hlcm1 (add_le_add_right (num 2 * H * blog X) hlcm2)
    have hBX : Δ ⊢[PRAAx] le B (num 2 * X) := by
      dsimp only [B, X, H]
      ipra_le sl (le_of_lt ShortWindowPrimorialStraddlingAndExactRH.rhRoot_lt_rhCutoff)
    have hblogX_L : Δ ⊢[PRAAx] le (blog X) L :=
      le_trans (blog_mono (show Δ ⊢[PRAAx] le X Y from by dsimp only [X, Y]; ipra_le 𝔞 rhCutoff))
        (le_add_left (blog Y) one)
    have h1 : Δ ⊢[PRAAx] le (num 3 * blog (lcmu X) + num 2 * B + num 8)
        (num 10 * X + num 6 * H * L + num 8) := by
      have ha := mul_le_mul_left (num 3) hlcm
      have hb := mul_le_mul_left (num 2) hBX
      have hc := mul_le_mul_left (num 6 * H) hblogX_L
      exact le_trans
        (add_le_add_right (num 8) (Common.add_le_add ha hb))
        (le_congr (by ipra_ring) (.eqRefl _)
          (add_le_add_right (num 8) (add_le_add_left (num 10 * X) hc)))
    have h10X : Δ ⊢[PRAAx] le (num 10 * X + num 8) (K * (num 6 * H)) := by
      have hs1 := add_le_add_right (num 8) (mul_le_mul_left (num 10) hX_lt_sq)
      have h20 : Δ ⊢[PRAAx] le (num 20 * H + num 18) (num 2 * (H * H)) := by
        have h11 : Δ ⊢[PRAAx] le (num 11) H := le_trans (by ipra_le 4) hH15
        have h22 : Δ ⊢[PRAAx] le (num 22 * H) (num 2 * (H * H)) :=
          le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 2 * H) h11)
        have h18_30 : Δ ⊢[PRAAx] le (num 18) (num 2 * H) :=
          le_trans (show Δ ⊢[PRAAx] le (num 18) (num 2 * num 15) from by ipra_le 12)
            (mul_le_mul_left (num 2) hH15)
        have h18 : Δ ⊢[PRAAx] le (num 20 * H + num 18) (num 22 * H) :=
          le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 20 * H) h18_30)
        exact le_trans h18 h22
      have hs1' : Δ ⊢[PRAAx] le (num 10 * X + num 8) (num 10 * (H * H) + (num 20 * H + num 18)) :=
        le_congr (.eqRefl _) (by ipra_ring) hs1
      exact le_trans hs1'
        (le_congr (.eqRefl _) (by dsimp only [K]; ipra_ring)
          (add_le_add_left (num 10 * (H * H)) h20))
    have h6HL : Δ ⊢[PRAAx] le (num 6 * H * L) (K * (num 3 * H * (L * L))) := by
      have ha : Δ ⊢[PRAAx] le (num 6 * H * L) (num 6 * H * (L * L)) :=
        mul_le_mul_left (num 6 * H) hL2
      have hb : Δ ⊢[PRAAx] le (num 6 * H * (L * L)) ((num 6 * H * (L * L)) * H) :=
        le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 6 * H * (L * L)) hH1)
      exact le_trans ha (le_congr (.eqRefl _) (by dsimp only [K]; ipra_ring) hb)
    have h10X' : Δ ⊢[PRAAx] le (num 10 * X + num 8) (K * (num 6 * H * (L * L))) :=
      le_trans h10X (le_congr (Common.mul_one_right _) (by ipra_ring)
        (mul_le_mul_left (K * (num 6 * H)) h1_le_LL))
    exact le_trans h1 (le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add h10X' h6HL))
  -- Combine fact4 and excessTail doubling bounds into pure-factorial-lcm hfwd and hbwd
  have hf4_hi := blog_fact_four_mul_upper (Γ := Δ) D
  have hf4_lo := blog_fact_four_mul_lower (Γ := Δ) D
  have hexc_lo := blog_excessTail_doubling_lower (Γ := Δ) (le_add_right X H)
  have hexc_hi := blog_excessTail_doubling_upper (Γ := Δ) (le_add_right X H)
  have hE_eq : Δ ⊢[PRAAx] excessTail Y B2 ≐ excessTail (two * X) (two * B) :=
    congrAp2 _ h2B_eq.eqSymm
      (congrPairT (.eqRefl zero) (congrPairT h2X_eq.eqSymm h2B_eq.eqSymm))
  have hE_log_eq := congrAp1 PacketLanguage.logCode hE_eq
  have hf4_log_eq := congrAp1 PacketLanguage.logCode (congrAp2 factF h4D_eq (.eqRefl zero))
  have hL4_eq : Δ ⊢[PRAAx] lcmLayersProduct (Y * B2) Y ≐ lcmLayersProduct (num 4 * D) Y :=
    congrAp2 _ (.eqRefl Y) h4D_eq
  have hL4_log_eq := congrAp1 PacketLanguage.logCode hL4_eq
  have hrest_eq : Δ ⊢[PRAAx]
      blog (lcmLayersProduct (num 4 * D) Y) + blog (excessTail Y B2) ≐ pureWindowRest Y B2 :=
    congrAdd hL4_log_eq.eqSymm (.eqRefl _)
  let Pf2 := P_fwd + H * (L * L)
  let Pb2 := P_bwd + H * (num 10 * (L * L))
  have hpure_fwd : Δ ⊢[PRAAx]
      le (blog (fact (Y * B2)) + num 4 * pureWindowRest X B)
         (num 4 * blog (fact D) + pureWindowRest Y B2 + K * Pf2) := by
    have hf4_hi' : Δ ⊢[PRAAx]
        le (blog (fact (Y * B2))) (num 4 * blog (fact D) + num 8 * D + num 4) :=
      le_congr hf4_log_eq.eqSymm (.eqRefl _) hf4_hi
    have hE_lo' : Δ ⊢[PRAAx]
        le (num 4 * blog (excessTail X B) + num 2 * B * blog (lcmu X) +
              blog (unweightedExcessBand X B))
           (blog (excessTail Y B2)) :=
      le_congr (.eqRefl _) hE_log_eq.eqSymm hexc_lo
    have s1 : Δ ⊢[PRAAx]
        le (blog (fact (Y * B2)) + num 4 * pureWindowRest X B)
           (num 4 * blog (fact D) + num 4 * blog (excessTail X B) +
              (num 8 * D + num 4 * blog (lcmLayersProduct D X)) + num 4) :=
      le_congr (.eqRefl _) (by dsimp only [pureWindowRest]; ipra_ring)
        (add_le_add_right (num 4 * pureWindowRest X B) hf4_hi')
    have s2 : Δ ⊢[PRAAx]
        le (num 4 * blog (fact D) + num 4 * blog (excessTail X B) +
              (num 8 * D + num 4 * blog (lcmLayersProduct D X)) + num 4)
           (num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y) +
              (num 4 * blog (excessTail X B) + num 2 * B * blog (lcmu X) +
                blog (unweightedExcessBand X B)) + K * P_fwd + num 4) :=
      le_congr (by dsimp only [X, H, Y, K, B, D]; ipra_ring)
        (by dsimp only [X, H, Y, K, B, D]; ipra_ring)
        (add_le_add_right (num 4)
          (add_le_add_left (num 4 * blog (fact D) + num 4 * blog (excessTail X B)) hfwd))
    have hs3_raw : Δ ⊢[PRAAx]
        le ((num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y) +
              (num 4 * blog (excessTail X B) + num 2 * B * blog (lcmu X) +
                blog (unweightedExcessBand X B)) + K * P_fwd) + num 4)
           ((num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y) +
              blog (excessTail Y B2) + K * P_fwd) + K * (H * (L * L))) :=
      Common.add_le_add
        (add_le_add_right (K * P_fwd)
          (add_le_add_left (num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y)) hE_lo'))
        h4_le_K
    have s3 : Δ ⊢[PRAAx]
        le (num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y) +
              (num 4 * blog (excessTail X B) + num 2 * B * blog (lcmu X) +
                blog (unweightedExcessBand X B)) + K * P_fwd + num 4)
           (num 4 * blog (fact D) + pureWindowRest Y B2 + K * Pf2) :=
      le_congr (.eqRefl _)
        ((congrAdd (congrAdd (.eqRefl (num 4 * blog (fact D))) hrest_eq) (.eqRefl (K * Pf2))).eqTrans
          (by dsimp only [Pf2]; ipra_ring))
        (le_congr (.eqRefl _) (by dsimp only [Pf2]; ipra_ring) hs3_raw)
    exact le_trans (le_trans s1 s2) s3
  have hpure_bwd : Δ ⊢[PRAAx]
      le (num 4 * blog (fact D) + pureWindowRest Y B2)
         (blog (fact (Y * B2)) + num 4 * pureWindowRest X B + K * Pb2) := by
    have hexp_eq : Δ ⊢[PRAAx] (num 2 * B + num 3) * succ (blog (lcmu X)) ≐
        num 2 * B * blog (lcmu X) + num 3 * blog (lcmu X) + num 2 * B + num 3 :=
      (congrMul (.eqRefl _) (succ_eq_add_one (Γ := Δ) (blog (lcmu X)))).eqTrans (by ipra_ring)
    have hE_hi' : Δ ⊢[PRAAx]
        le (blog (excessTail Y B2))
           (num 4 * blog (excessTail X B) + num 2 * B * blog (lcmu X) +
              blog (unweightedExcessBand X B) + (num 3 * blog (lcmu X) + num 2 * B + num 8)) :=
      le_congr hE_log_eq.eqSymm
        ((congrAdd (congrAdd (congrAdd (.eqRefl _) hexp_eq) (.eqRefl _)) (.eqRefl _)).eqTrans
          (by ipra_ring))
        hexc_hi
    have hf4_lo' : Δ ⊢[PRAAx]
        le (num 4 * blog (fact D) + num 8 * D)
           (blog (fact (Y * B2)) + (num 3 * blog (succ (num 4 * D)) + num 3)) :=
      le_congr (.eqRefl _)
        ((congrAdd (congrAdd hf4_log_eq.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))
        hf4_lo
    have hs1_raw : Δ ⊢[PRAAx]
        le ((num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y)) + blog (excessTail Y B2))
           ((num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y)) +
              (num 4 * blog (excessTail X B) + num 2 * B * blog (lcmu X) +
                blog (unweightedExcessBand X B) + (num 3 * blog (lcmu X) + num 2 * B + num 8))) :=
      add_le_add_left (num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y)) hE_hi'
    have s1 : Δ ⊢[PRAAx]
        le (num 4 * blog (fact D) + pureWindowRest Y B2)
           (num 4 * blog (fact D) + num 4 * blog (excessTail X B) +
              (blog (lcmLayersProduct (num 4 * D) Y) + num 2 * B * blog (lcmu X) +
                blog (unweightedExcessBand X B)) + (num 3 * blog (lcmu X) + num 2 * B + num 8)) :=
      le_congr
        ((by ipra_ring : Δ ⊢[PRAAx]
          (num 4 * blog (fact D) + blog (lcmLayersProduct (num 4 * D) Y)) + blog (excessTail Y B2) ≐
          num 4 * blog (fact D) + (blog (lcmLayersProduct (num 4 * D) Y) + blog (excessTail Y B2))).eqTrans
            (congrAdd (.eqRefl (num 4 * blog (fact D))) hrest_eq))
        (by ipra_ring)
        hs1_raw
    have s2 : Δ ⊢[PRAAx]
        le (num 4 * blog (fact D) + num 4 * blog (excessTail X B) +
              (blog (lcmLayersProduct (num 4 * D) Y) + num 2 * B * blog (lcmu X) +
                blog (unweightedExcessBand X B)) + (num 3 * blog (lcmu X) + num 2 * B + num 8))
           ((num 4 * blog (fact D) + num 8 * D) + num 4 * pureWindowRest X B + K * P_bwd +
              (num 3 * blog (lcmu X) + num 2 * B + num 8)) :=
      le_congr (by dsimp only [X, H, Y, K, B, D]; ipra_ring)
        (by dsimp only [pureWindowRest, X, H, Y, K, B, D]; ipra_ring)
        (add_le_add_right (num 3 * blog (lcmu X) + num 2 * B + num 8)
          (add_le_add_left (num 4 * blog (fact D) + num 4 * blog (excessTail X B)) hbwd))
    have htot_err : Δ ⊢[PRAAx]
        le ((num 3 * blog (succ (num 4 * D)) + num 3) +
            (num 3 * blog (lcmu X) + num 2 * B + num 8))
           (K * (H * (num 10 * (L * L)))) :=
      le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add hfact4_err hexc_err)
    have s3 : Δ ⊢[PRAAx]
        le ((num 4 * blog (fact D) + num 8 * D) + num 4 * pureWindowRest X B + K * P_bwd +
              (num 3 * blog (lcmu X) + num 2 * B + num 8))
           (blog (fact (Y * B2)) + num 4 * pureWindowRest X B + K * Pb2) := by
      have ha := add_le_add_right
        (num 4 * pureWindowRest X B + K * P_bwd + (num 3 * blog (lcmu X) + num 2 * B + num 8))
        hf4_lo'
      have hb := add_le_add_left (blog (fact (Y * B2)) + num 4 * pureWindowRest X B + K * P_bwd)
        htot_err
      have ha' : Δ ⊢[PRAAx]
          le ((num 4 * blog (fact D) + num 8 * D) + num 4 * pureWindowRest X B + K * P_bwd +
                (num 3 * blog (lcmu X) + num 2 * B + num 8))
             (blog (fact (Y * B2)) + num 4 * pureWindowRest X B + K * P_bwd +
                ((num 3 * blog (succ (num 4 * D)) + num 3) +
                  (num 3 * blog (lcmu X) + num 2 * B + num 8))) :=
        le_congr (by ipra_ring) (by ipra_ring) ha
      have hb' : Δ ⊢[PRAAx]
          le (blog (fact (Y * B2)) + num 4 * pureWindowRest X B + K * P_bwd +
                ((num 3 * blog (succ (num 4 * D)) + num 3) +
                  (num 3 * blog (lcmu X) + num 2 * B + num 8)))
             (blog (fact (Y * B2)) + num 4 * pureWindowRest X B + K * Pb2) :=
        le_congr (.eqRefl _) (by dsimp only [Pb2]; ipra_ring) hb
      exact le_trans ha' hb'
    exact le_trans (le_trans s1 s2) s3
  -- Lift pure-factorial-lcm bounds to single-pair prime-window bounds
  have h1_lo := hwin_lo Y B2 hY1 (le_add_right Y K)
  have h2_hi := hwin_hi X B hX1 (le_add_right X H)
  have h3_lo := hwin_lo X B hX1 (le_add_right X H)
  have h4_hi := hwin_hi Y B2 hY1 (le_add_right Y K)
  have hfwd_prime : Δ ⊢[PRAAx]
      le (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero))
         (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X B zero) +
          K * (Pf2 + H * (num 9 * (L * L)))) := by
    have hsum1 := Common.add_le_add hpure_fwd hH_X
    have s1 : Δ ⊢[PRAAx]
        le (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero) + windowRest Y B2 +
              num 4 * windowRest X B)
           (num 4 * blog (fact (X * B)) + (pureWindowRest Y B2 + K * Pf2 + K * (num 8 * H * (L * L)))) :=
      le_trans (add_le_add_right (num 4 * windowRest X B) h1_lo)
        (le_congr (by dsimp only [windowRest, pureWindowRest]; ipra_ring)
          (by dsimp only [D]; ipra_ring) hsum1)
    have s2 := le_trans s1
      (add_le_add_right (pureWindowRest Y B2 + K * Pf2 + K * (num 8 * H * (L * L)))
        (mul_le_mul_left (num 4) h2_hi))
    have s3 := le_trans (le_congr (.eqRefl _) (by ipra_ring) s2)
      (add_le_add_left
        (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X B zero) +
          (num 4 * windowRest X B + pureWindowRest Y B2) + K * (Pf2 + H * (num 8 * (L * L))))
        h12_le_K)
    have s3' : Δ ⊢[PRAAx]
        le (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero) + windowRest Y B2 +
              num 4 * windowRest X B)
           (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X B zero) +
              (num 4 * windowRest X B + pureWindowRest Y B2) + K * (Pf2 + H * (num 9 * (L * L)))) :=
      le_congr (.eqRefl _) (by ipra_ring) s3
    have s4 := le_trans s3'
      (le_add_right
        (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X B zero) +
          (num 4 * windowRest X B + pureWindowRest Y B2) + K * (Pf2 + H * (num 9 * (L * L))))
        (blog (projectedProduct unitWeight higherOnlyProfile Y B2 zero)))
    refine le_of_add_le_add_right (c := num 4 * windowRest X B + windowRest Y B2) ?_
    exact le_congr (by dsimp only [windowRest, pureWindowRest]; ipra_ring)
      (by dsimp only [windowRest, pureWindowRest]; ipra_ring) s4
  have hbwd_prime : Δ ⊢[PRAAx]
      le (num 4 * blog (projectedProduct unitWeight primeOnlyProfile X B zero))
         (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero) +
          K * (Pb2 + H * (num 5 * (L * L)))) := by
    have hsum1 := Common.add_le_add hpure_bwd hH_2X
    have s1 : Δ ⊢[PRAAx]
        le (num 4 * (blog (projectedProduct unitWeight primeOnlyProfile X B zero) + windowRest X B) +
              windowRest Y B2)
           (blog (fact (Y * B2)) + (num 4 * pureWindowRest X B + K * Pb2 + K * (num 4 * H * (L * L)))) :=
      le_trans (add_le_add_right (windowRest Y B2) (mul_le_mul_left (num 4) h3_lo))
        (le_congr (by dsimp only [windowRest, pureWindowRest, D]; ipra_ring)
          (by ipra_ring) hsum1)
    have s2 := le_trans s1
      (add_le_add_right (num 4 * pureWindowRest X B + K * Pb2 + K * (num 4 * H * (L * L))) h4_hi)
    have s3 := le_trans (le_congr (.eqRefl _) (by ipra_ring) s2)
      (add_le_add_left
        (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero) +
          (num 4 * pureWindowRest X B + windowRest Y B2) + K * (Pb2 + H * (num 4 * (L * L))))
        h3_le_K)
    have s3' : Δ ⊢[PRAAx]
        le (num 4 * (blog (projectedProduct unitWeight primeOnlyProfile X B zero) + windowRest X B) +
              windowRest Y B2)
           (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero) +
              (num 4 * pureWindowRest X B + windowRest Y B2) + K * (Pb2 + H * (num 5 * (L * L)))) :=
      le_congr (.eqRefl _) (by ipra_ring) s3
    have s4 := le_trans s3'
      (le_add_right
        (blog (projectedProduct unitWeight primeOnlyProfile Y B2 zero) +
          (num 4 * pureWindowRest X B + windowRest Y B2) + K * (Pb2 + H * (num 5 * (L * L))))
        (num 4 * blog (projectedProduct unitWeight higherOnlyProfile X B zero)))
    refine le_of_add_le_add_right (c := num 4 * windowRest X B + windowRest Y B2) ?_
    exact le_congr (by dsimp only [windowRest, pureWindowRest]; ipra_ring)
      (by dsimp only [windowRest, pureWindowRest]; ipra_ring) s4
  have hbud_fwd' : Δ ⊢[PRAAx] le (Pf2 + H * (num 9 * (L * L))) (H * (num 63987 * (L * L))) :=
    le_congr (by dsimp only [Pf2, H, L, Y]; ipra_ring) (by dsimp only [H, L, Y]; ipra_ring)
      (Common.add_le_add hbud_fwd (le_refl (H * (num 10 * (L * L)))))
  have hbud_bwd' : Δ ⊢[PRAAx] le (Pb2 + H * (num 5 * (L * L))) (H * (num 63987 * (L * L))) :=
    le_congr (by dsimp only [Pb2, H, L, Y]; ipra_ring) (by dsimp only [H, L, Y]; ipra_ring)
      (Common.add_le_add hbud_bwd (le_refl (H * (num 15 * (L * L)))))
  exact rh_of_single_short_prime_window_pair
    (Pf2 + H * (num 9 * (L * L))) (Pb2 + H * (num 5 * (L * L)))
    hfwd_prime hbwd_prime hbud_fwd' hbud_bwd'

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowSinglePairAndDoublingRH
