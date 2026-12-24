import IPRADerivations.AnalyticNumberTheory.Riemann.ShortWindowSinglePairAndDoublingRH
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LcmSuccAndDoubleLayerBounds

/-!
# Odd-Even `lcmLayers` Splitting and `pwLayers` Reduction for `RiemannIPRA.RH`

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports).

Combines:
- `LcmDoubling.lcmLayers_two_mul_split`, `LcmDoubling.lcmLayersEven_four_eq`,
- `LcmSuccAndDoubleLayerBounds.lcmLayers_two_mul_D_{le_lower,le_upper}`, and
- `ShortWindowSinglePairAndDoublingRH.rh_of_single_short_lcm_and_excess_band_bounds`

to split `lcmLayers (4D) (2X)` into `lcmLayersOdd (4D) X · lcmLayers (2D) X`,
bracket `lcmLayers (2D) X` between `lcmLayers D X · pwLayers D X` and
`lcmLayers D X · pwLayers D X · (2D + 1)^X`, and **cancel one copy of
`blog(lcmLayers D X)` from both sides**!

This reduces `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH` to two-sided
bounds between:
- `8·D + 3·blog(lcmLayers D X)`, and
- `blog(lcmLayersOdd (4D) X) + blog(pwLayers D X) + 2·B·blog(lcmu X) + blog(unweightedExcessBand X B)`
with budgets `63,977` (forward) and `63,969` (backward), where `X = rhCutoff`,
`H = rhRoot`, `B = X + H`, `D = X * B`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.OddEvenLcmAndPwLayersRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmDoubling
  (lcmLayers lcmLayersOdd pwLayers lcmLayers_pos lcmLayersOdd_pos pwLayers_pos
   lcmLayers_two_mul_split lcmLayersEven_four_eq
   lcmLayers_two_mul_D_le_lower lcmLayers_two_mul_D_le_upper)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow (unweightedExcessBand)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
  (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
  (blog_mul_le_blog_add_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
  (blog_pw_le_mul_succ_blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH
  (lcmLayersProduct)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowSinglePairAndDoublingRH
  (blog_add_blog_le_blog_mul rh_of_single_short_lcm_and_excess_band_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_of_pos' {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl one) h.eqSymm (Common.one_le_succ (pred a))

/-- `lcmLayersProduct` and `LcmDoubling.lcmLayers` are definitionally equal. -/
theorem lcmLayersProduct_eq_lcmLayers (D m : PTm n) :
    lcmLayersProduct D m = lcmLayers D m := rfl

-- ============================================================================
-- Section 1: Exact odd-even splitting and doubling brackets for lcmLayers (4D, 2m)
-- ============================================================================

/-- `lcmLayers (4D) (2m) = lcmLayersOdd (4D) m · lcmLayers (2D) m`. -/
theorem lcmLayers_four_two_eq (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayers (num 4 * D) (two * m) ≐
      lcmLayersOdd (num 4 * D) m * lcmLayers (two * D) m :=
  (lcmLayers_two_mul_split (num 4 * D) m).eqTrans
    (congrMul (.eqRefl _) (lcmLayersEven_four_eq D m))

/-- Lower bracket:
`lcmLayersOdd (4D) m · (lcmLayers D m · pwLayers D m) ≤ lcmLayers (4D) (2m)`. -/
theorem lcmLayers_four_two_le_lower (D m : PTm n) :
    Γ ⊢[PRAAx] le (lcmLayersOdd (num 4 * D) m * (lcmLayers D m * pwLayers D m))
      (lcmLayers (num 4 * D) (two * m)) :=
  le_congr (.eqRefl _) (lcmLayers_four_two_eq D m).eqSymm
    (mul_le_mul_left (lcmLayersOdd (num 4 * D) m) (lcmLayers_two_mul_D_le_lower D m))

/-- Upper bracket:
`lcmLayers (4D) (2m) ≤ lcmLayersOdd (4D) m · (lcmLayers D m · pwLayers D m · (2D + 1)^m)`. -/
theorem lcmLayers_four_two_le_upper (D m : PTm n) :
    Γ ⊢[PRAAx] le (lcmLayers (num 4 * D) (two * m))
      (lcmLayersOdd (num 4 * D) m *
        (lcmLayers D m * pwLayers D m * pw (succ (two * D)) m)) :=
  le_congr (lcmLayers_four_two_eq D m).eqSymm (.eqRefl _)
    (mul_le_mul_left (lcmLayersOdd (num 4 * D) m) (lcmLayers_two_mul_D_le_upper D m))

/-- `blog` lower bracket for `lcmLayers (4D) (2m)`. -/
theorem blog_lcmLayers_four_two_lower (D m : PTm n) :
    Γ ⊢[PRAAx] le
      (blog (lcmLayersOdd (num 4 * D) m) + blog (lcmLayers D m) + blog (pwLayers D m))
      (blog (lcmLayers (num 4 * D) (two * m))) := by
  have hO1 : Γ ⊢[PRAAx] le one (lcmLayersOdd (num 4 * D) m) :=
    one_le_of_pos' (lcmLayersOdd_pos (num 4 * D) m)
  have hL1 : Γ ⊢[PRAAx] le one (lcmLayers D m) := one_le_of_pos' (lcmLayers_pos D m)
  have hP1 : Γ ⊢[PRAAx] le one (pwLayers D m) := one_le_of_pos' (pwLayers_pos D m)
  have hLP1 : Γ ⊢[PRAAx] le one (lcmLayers D m * pwLayers D m) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hL1 hP1)
  have hm1 := blog_add_blog_le_blog_mul hO1 hLP1
  have hm2 := blog_add_blog_le_blog_mul hL1 hP1
  have hadd : Γ ⊢[PRAAx]
      le (blog (lcmLayersOdd (num 4 * D) m) + blog (lcmLayers D m) + blog (pwLayers D m))
         (blog (lcmLayersOdd (num 4 * D) m) + blog (lcmLayers D m * pwLayers D m)) :=
    le_congr (add_assoc _ _ _).eqSymm (.eqRefl _)
      (add_le_add_left (blog (lcmLayersOdd (num 4 * D) m)) hm2)
  exact le_trans (le_trans hadd hm1) (blog_mono (lcmLayers_four_two_le_lower D m))

/-- `blog` upper bracket for `lcmLayers (4D) (2m)` (for `1 ≤ m`). -/
theorem blog_lcmLayers_four_two_upper {D m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le
      (blog (lcmLayers (num 4 * D) (two * m)))
      (blog (lcmLayersOdd (num 4 * D) m) + blog (lcmLayers D m) + blog (pwLayers D m) +
        m * succ (blog (succ (two * D))) + num 3) := by
  have h1 := blog_mono (lcmLayers_four_two_le_upper (Γ := Γ) D m)
  have h2 := blog_mul_le_blog_add_one (Γ := Γ)
    (lcmLayersOdd (num 4 * D) m)
    (lcmLayers D m * pwLayers D m * pw (succ (two * D)) m)
  have h3 := blog_mul_le_blog_add_one (Γ := Γ)
    (lcmLayers D m * pwLayers D m)
    (pw (succ (two * D)) m)
  have h4 := blog_mul_le_blog_add_one (Γ := Γ) (lcmLayers D m) (pwLayers D m)
  have h5 : Γ ⊢[PRAAx] le (blog (pw (succ (two * D)) m)) (m * succ (blog (succ (two * D)))) :=
    blog_pw_le_mul_succ_blog hm
  have hmid1 : Γ ⊢[PRAAx]
      le (blog (lcmLayers D m * pwLayers D m) + blog (pw (succ (two * D)) m) + one)
         (blog (lcmLayers D m) + blog (pwLayers D m) + m * succ (blog (succ (two * D))) + two) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right one (Common.add_le_add h4 h5))
  have hmid2 : Γ ⊢[PRAAx]
      le (blog (lcmLayers D m * pwLayers D m * pw (succ (two * D)) m))
         (blog (lcmLayers D m) + blog (pwLayers D m) + m * succ (blog (succ (two * D))) + two) :=
    le_trans h3 hmid1
  have htot : Γ ⊢[PRAAx]
      le (blog (lcmLayersOdd (num 4 * D) m) +
            blog (lcmLayers D m * pwLayers D m * pw (succ (two * D)) m) + one)
         (blog (lcmLayersOdd (num 4 * D) m) + blog (lcmLayers D m) + blog (pwLayers D m) +
            m * succ (blog (succ (two * D))) + num 3) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right one (add_le_add_left (blog (lcmLayersOdd (num 4 * D) m)) hmid2))
  exact le_trans (le_trans h1 h2) htot

-- ============================================================================
-- Section 2: Absorbing the layer-doubling slack into 3 units of the RH budget
-- ============================================================================

/-- On `largeRootRange`, `rhCutoff ≤ 2 · rhRoot²`. -/
theorem rhCutoff_le_two_rhRoot_sq :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] le rhCutoff (num 2 * (rhRoot * rhRoot)) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let H : PTm 1 := rhRoot
  have hH15 : Δ ⊢[PRAAx] le (num 15) H :=
    le_trans (by ipra_le 510985) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hH3 : Δ ⊢[PRAAx] le (num 3) H := le_trans (by ipra_le 12) hH15
  have hXlt : Δ ⊢[PRAAx] lt X ((H + one) * (H + one)) := lt_isqrt_succ_sq X
  have h2H1 : Δ ⊢[PRAAx] le (num 2 * H + one) (H * H) := by
    have hmul : Δ ⊢[PRAAx] le (num 3 * H) (H * H) := mul_le_mul_right H hH3
    have hstep : Δ ⊢[PRAAx] le (num 2 * H + one) (num 3 * H) := by
      have h1 : Δ ⊢[PRAAx] le one H := le_trans (by ipra_le 2) hH3
      exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 2 * H) h1)
    exact le_trans hstep hmul
  have hsq_le : Δ ⊢[PRAAx] le ((H + one) * (H + one)) (num 2 * (H * H)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (H * H) h2H1)
  exact le_trans (le_of_lt hXlt) hsq_le

/-- On `largeRootRange`, the doubling slack `X · succ(blog(2D + 1)) + 3` fits
inside `3` units of the `2 · H · (H · L²)` RH budget. -/
theorem double_layer_slack_budget_le :
    let X := rhCutoff
    let H := rhRoot
    let B := X + H
    let D := X * B
    let L := num 1 + blog (num 2 * X)
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (X * succ (blog (succ (two * D))) + num 3)
         (num 2 * H * (num 3 * H * (L * L))) := by
  intro X H B D L
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hH1 : Δ ⊢[PRAAx] le one H :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hH2 : Δ ⊢[PRAAx] le two H :=
    le_trans (by ipra_le 510998) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hX1 : Δ ⊢[PRAAx] le one X := by ipra_le [X] 𝔞 (var 0) + 99
  have hL1 : Δ ⊢[PRAAx] le one L := le_add_right one (blog (num 2 * X))
  have h2D1_le : Δ ⊢[PRAAx] le (succ (two * D)) ((num 2 * X) * (num 2 * X)) := by
    have hsum : Δ ⊢[PRAAx] le (two * X * H + one) (num 2 * X * X) := by
      have hH_lt_X : Δ ⊢[PRAAx] le (H + one) X := by
        have hHsq : Δ ⊢[PRAAx] le (H * H) X := isqrt_le X
        have hstep : Δ ⊢[PRAAx] le (H + one) (H * H) :=
          le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left H hH1))
            (mul_le_mul_right H hH2)
        exact le_trans hstep hHsq
      have h1_le_2X : Δ ⊢[PRAAx] le one (two * X) :=
        le_trans hX1 (le_congr (one_mul X) (.eqRefl _) (mul_le_mul_right X Common.one_le_two))
      have ha : Δ ⊢[PRAAx] le (two * X * H + one) (two * X * (H + one)) :=
        le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (two * X * H) h1_le_2X)
      exact le_trans ha (mul_le_mul_left (two * X) hH_lt_X)
    have hs : Δ ⊢[PRAAx] succ (two * D) ≐ two * X * X + (two * X * H + one) := by
      have hss := succ_eq_add_one (Γ := Δ) (two * D)
      exact hss.eqTrans (by dsimp only [D, B]; ipra_ring)
    exact le_congr hs.eqSymm (by ipra_ring) (add_le_add_left (two * X * X) hsum)
  have hblog : Δ ⊢[PRAAx] le (succ (blog (succ (two * D)))) (num 2 * L) := by
    have hb1 := blog_mono h2D1_le
    have hb2 := blog_mul_le_blog_add_one (Γ := Δ) (num 2 * X) (num 2 * X)
    have hsb : Δ ⊢[PRAAx]
        le (succ (blog (succ (two * D)))) (blog (num 2 * X) + blog (num 2 * X) + one + one) :=
      le_congr (succ_eq_add_one _).eqSymm (.eqRefl _) (add_le_add_right one (le_trans hb1 hb2))
    exact le_congr (.eqRefl _) (by dsimp only [L]; ipra_ring) hsb
  have hX_le : Δ ⊢[PRAAx] le X (num 2 * (H * H)) := rhCutoff_le_two_rhRoot_sq
  have hmain : Δ ⊢[PRAAx] le (X * succ (blog (succ (two * D)))) (num 4 * (H * H) * L) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul hX_le hblog)
  have h3_le : Δ ⊢[PRAAx] le (num 3) (num 2 * (H * H) * L) := by
    have hHH : Δ ⊢[PRAAx] le (num 2) (H * H) :=
      le_trans hH2 (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hH1))
    have hHH1 : Δ ⊢[PRAAx] le (num 2) (H * H * L) :=
      le_trans hHH (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (H * H) hL1))
    exact le_trans (by ipra_le 1) (le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left (num 2) hHH1))
  have hstep : Δ ⊢[PRAAx]
      le (X * succ (blog (succ (two * D))) + num 3) (num 6 * (H * H) * L) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add hmain h3_le)
  have hL_sq : Δ ⊢[PRAAx] le L (L * L) :=
    le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hL1)
  have hfin : Δ ⊢[PRAAx] le (num 6 * (H * H) * L) (num 2 * H * (num 3 * H * (L * L))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 6 * (H * H)) hL_sq)
  exact le_trans hstep hfin

-- ============================================================================
-- Section 3: Odd-LCM + pwLayers RiemannIPRA.RH Endpoint
-- ============================================================================

/-- **Odd-LCM + `pwLayers` `RiemannIPRA.RH` Endpoint**:
splits `lcmLayers (4D) (2X)` into `lcmLayersOdd (4D) X · lcmLayers (2D) X`,
applies the `pwLayers` doubling sandwich, and cancels one copy of
`blog(lcmLayers D X)` from both sides! Leaves budgets `63,977` (forward) and
`63,969` (backward). -/
theorem rh_of_odd_lcm_and_pw_layers_bounds
    (P_fwd P_bwd : PTm 1)
    (hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      let X := rhCutoff
      let H := rhRoot
      let B := X + H
      let D := X * B
      le (num 8 * D + num 3 * blog (lcmLayers D X))
         (blog (lcmLayersOdd (num 4 * D) X) +
          blog (pwLayers D X) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B) +
          num 2 * H * P_fwd))
    (hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      let X := rhCutoff
      let H := rhRoot
      let B := X + H
      let D := X * B
      le (blog (lcmLayersOdd (num 4 * D) X) +
          blog (pwLayers D X) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B))
         (num 8 * D + num 3 * blog (lcmLayers D X) +
          num 2 * H * P_bwd))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le P_fwd
         (rhRoot * (num 63977 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le P_bwd
         (rhRoot * (num 63969 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let H : PTm 1 := rhRoot
  let B : PTm 1 := X + H
  let D : PTm 1 := X * B
  let L : PTm 1 := num 1 + blog (num 2 * X)
  let slack : PTm 1 := num 3 * H * (L * L)
  have hX1 : Δ ⊢[PRAAx] le one X := by ipra_le [X] 𝔞 (var 0) + 99
  have hfwd0 : Δ ⊢[PRAAx]
      le (num 8 * D + num 3 * blog (lcmLayers D X))
         (blog (lcmLayersOdd (num 4 * D) X) +
          blog (pwLayers D X) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B) +
          num 2 * H * P_fwd) := hfwd
  have hbwd0 : Δ ⊢[PRAAx]
      le (blog (lcmLayersOdd (num 4 * D) X) +
          blog (pwLayers D X) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B))
         (num 8 * D + num 3 * blog (lcmLayers D X) +
          num 2 * H * P_bwd) := hbwd
  have hfwd_full : Δ ⊢[PRAAx]
      le (num 8 * D + num 4 * blog (lcmLayers D X))
         (blog (lcmLayers (num 4 * D) (two * X)) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B) +
          num 2 * H * P_fwd) := by
    have hlow := blog_lcmLayers_four_two_lower (Γ := Δ) D X
    have hstep := add_le_add_right (blog (lcmLayers D X)) hfwd0
    have hadd := add_le_add_right
      (num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B) + num 2 * H * P_fwd) hlow
    have hstep' : Δ ⊢[PRAAx]
        le (num 8 * D + num 4 * blog (lcmLayers D X))
           ((blog (lcmLayersOdd (num 4 * D) X) + blog (lcmLayers D X) + blog (pwLayers D X)) +
            (num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B) + num 2 * H * P_fwd)) :=
      le_congr (by ipra_ring) (by ipra_ring) hstep
    have hadd' : Δ ⊢[PRAAx]
        le ((blog (lcmLayersOdd (num 4 * D) X) + blog (lcmLayers D X) + blog (pwLayers D X)) +
            (num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B) + num 2 * H * P_fwd))
           (blog (lcmLayers (num 4 * D) (two * X)) +
            num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B) + num 2 * H * P_fwd) :=
      le_congr (.eqRefl _) (by ipra_ring) hadd
    exact le_trans hstep' hadd'
  have hbwd_full : Δ ⊢[PRAAx]
      le (blog (lcmLayers (num 4 * D) (two * X)) +
          num 2 * B * blog (lcmu X) +
          blog (unweightedExcessBand X B))
         (num 8 * D + num 4 * blog (lcmLayers D X) +
          num 2 * H * (P_bwd + slack)) := by
    have hup := blog_lcmLayers_four_two_upper (Γ := Δ) (D := D) hX1
    have hsl : Δ ⊢[PRAAx] le (X * succ (blog (succ (two * D))) + num 3) (num 2 * H * slack) :=
      double_layer_slack_budget_le
    have hup' : Δ ⊢[PRAAx]
        le (blog (lcmLayers (num 4 * D) (two * X)))
           (blog (lcmLayersOdd (num 4 * D) X) + blog (lcmLayers D X) + blog (pwLayers D X) +
            num 2 * H * slack) :=
      le_trans hup (le_congr (by ipra_ring) (by ipra_ring)
        (add_le_add_left (blog (lcmLayersOdd (num 4 * D) X) + blog (lcmLayers D X) + blog (pwLayers D X)) hsl))
    have h1 := add_le_add_right (num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B)) hup'
    have h1' : Δ ⊢[PRAAx]
        le (blog (lcmLayers (num 4 * D) (two * X)) +
            num 2 * B * blog (lcmu X) +
            blog (unweightedExcessBand X B))
           (blog (lcmLayersOdd (num 4 * D) X) + blog (pwLayers D X) +
            num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B) +
            (blog (lcmLayers D X) + num 2 * H * slack)) :=
      le_congr (by ipra_ring) (by ipra_ring) h1
    have h2 := add_le_add_right (blog (lcmLayers D X) + num 2 * H * slack) hbwd0
    have h2' : Δ ⊢[PRAAx]
        le (blog (lcmLayersOdd (num 4 * D) X) + blog (pwLayers D X) +
            num 2 * B * blog (lcmu X) + blog (unweightedExcessBand X B) +
            (blog (lcmLayers D X) + num 2 * H * slack))
           (num 8 * D + num 4 * blog (lcmLayers D X) +
            num 2 * H * (P_bwd + slack)) :=
      le_congr (.eqRefl _) (by ipra_ring) h2
    exact le_trans h1' h2'
  have hbud_bwd_full : Δ ⊢[PRAAx] le (P_bwd + slack) (H * (num 63972 * (L * L))) :=
    le_congr (.eqRefl _) (by dsimp only [slack, L, H, X]; ipra_ring)
      (add_le_add_right slack hbud_bwd)
  exact rh_of_single_short_lcm_and_excess_band_bounds P_fwd (P_bwd + slack)
    hfwd_full hbwd_full hbud_fwd hbud_bwd_full

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.OddEvenLcmAndPwLayersRH
