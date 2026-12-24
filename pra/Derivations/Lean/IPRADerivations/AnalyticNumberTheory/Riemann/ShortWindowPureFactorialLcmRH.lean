import IPRADerivations.AnalyticNumberTheory.Riemann.ShortWindowPrimorialStraddlingAndExactRH
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ShortWindowHigherPowerBounds

/-!
# Pure Short-Window Factorial/LCM `RiemannIPRA.RH` Endpoint

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), combining Wave 30
(`ShortWindowPrimorialStraddlingAndExactRH`) and Wave 31
(`ShortWindowHigherPowerBounds`) to unconditionally eliminate all four
`higherOnlyProfile` factors from `rh_of_short_window_exact_factorial_bounds`.

1. **General Short-Window Higher-Power `blog` Bounds**:
   - `one_le_isqrt_of_one_le`: `1 ≤ B → 1 ≤ isqrt B`.
   - `isqrt_le_of_lt_succ_sq`: `B < (M + 1)² → isqrt B ≤ M`.
   - `blog_short_higher_window_le`: for `1 ≤ A`, `1 ≤ B ∸ A`,
     `blog Q_higher(A, B) ≤ (B ∸ A) · (isqrt B · succ (blog B))`.

2. **Uniform Endpoint Caps on `largeRootRange` (`X = rhCutoff`, `H = rhRoot`)**:
   - `two_rhCutoff_le_two_rhRoot_succ_sq`: `2X < (2H + 1)²` and
     `isqrt_two_rhCutoff_le_two_rhRoot`: `isqrt (2X) ≤ 2H`.
   - `short_endpoints_le_four_rhCutoff`: `2X + 2H ≤ 2 · (2X)`.
   - `isqrt_short_endpoints_le_two_rhRoot`: `isqrt (2X + 2H) ≤ 2H`.
   - `blog_succ_short_endpoint_le`: `succ (blog (2X + 2H)) ≤ 2 · (1 + blog (2X))`.
   - Explicit higher-power bounds on the two left-hand windows `(X ∸ H, X)` and
     `(2X ∸ 2H, 2X)`, plus the upper bound on `(X, X + H)` and `(2X, 2X + 2H)`.

3. **Pure Short-Window Factorial/LCM `RiemannIPRA.RH` Endpoint**:
   - `pureWindowRest A B := blog (lcmLayersProduct (A * B) A) + blog (excessTail A B)`.
   - `rh_of_short_window_pure_factorial_lcm_bounds`: unconditionally discharges
     all four `higherOnlyProfile` terms using at most `2` units of the `63,992`
     budget on both `hfwd` and `hbwd` (leaving budget `63,990`), reducing
     `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH` purely to `blog((A·B)!)`
     vs `pureWindowRest A B` across the four straddling short windows.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPureFactorialLcmRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
  (projectedProduct higherOnlyProfile unweighted_short_higher_cost_le)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
  (blog_mul_le_blog_add_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
  (unitWeight blog_pw_le_mul_succ_blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH
  (lcmLayersProduct)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.FactorialTailDivisibilityAndHigherPowerDischargeRH
  (excessTail)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPrimorialStraddlingAndExactRH
  (windowRest rhRoot_lt_rhCutoff two_rhRoot_lt_two_rhCutoff
   rh_of_short_window_exact_factorial_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem monus_sub_eq {X H : PTm n} (h : Γ ⊢[PRAAx] le H X) :
    Γ ⊢[PRAAx] monus X (monus X H) ≐ H := by
  have he : Γ ⊢[PRAAx] H + monus X H ≐ X := (eq_add_of_le h).eqSymm
  have hle : Γ ⊢[PRAAx] le (monus X H) X := le_congr (.eqRefl _) he (le_add_left _ H)
  have hsum : Γ ⊢[PRAAx] monus X (monus X H) + monus X H ≐ H + monus X H :=
    (add_comm _ _).eqTrans ((eq_add_of_le hle).eqSymm.eqTrans he.eqSymm)
  exact le_antisymm
    (le_of_add_le_add_right (c := monus X H) (le_congr (.eqRefl _) hsum (le_refl _)))
    (le_of_add_le_add_right (c := monus X H) (le_congr hsum (.eqRefl _) (le_refl _)))

private theorem monus_add_eq (X H : PTm n) :
    Γ ⊢[PRAAx] monus (X + H) X ≐ H := by
  have hsum : Γ ⊢[PRAAx] monus (X + H) X + X ≐ H + X :=
    (add_comm _ _).eqTrans ((eq_add_of_le (le_add_right X H)).eqSymm.eqTrans (add_comm X H))
  exact le_antisymm
    (le_of_add_le_add_right (c := X) (le_congr (.eqRefl _) hsum (le_refl _)))
    (le_of_add_le_add_right (c := X) (le_congr hsum (.eqRefl _) (le_refl _)))

-- ============================================================================
-- Section 1: General short-window higher-power blog bounds
-- ============================================================================

/-- If `1 ≤ B`, then `1 ≤ isqrt B`. -/
theorem one_le_isqrt_of_one_le (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (isqrt B) := by
  ipra_cases (zero_or_succ (isqrt B)) as [hz, hs] with [hB]
  · let Γ' : List (Fm PTm n) := (isqrt B ≐ zero) :: Γ
    have hlt : Γ' ⊢[PRAAx] lt B one := by
      have h1 : Γ' ⊢[PRAAx] lt B ((isqrt B + one) * (isqrt B + one)) := lt_isqrt_succ_sq B
      exact le_congr (.eqRefl (succ B))
        (congrMul ((congrAdd hz (.eqRefl one)).eqTrans (zero_add one))
                  ((congrAdd hz (.eqRefl one)).eqTrans (zero_add one))
          |>.eqTrans (one_mul one)) h1
    exact lt_irrefl one _ (lt_of_le_of_lt hB hlt)
  · exact le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _)

/-- If `B < (M + 1)²`, then `isqrt B ≤ M`. -/
theorem isqrt_le_of_lt_succ_sq (B M : PTm n) (h : Γ ⊢[PRAAx] lt B (succ M * succ M)) :
    Γ ⊢[PRAAx] le (isqrt B) M := by
  ipra_cases (lt_or_le M (isqrt B)) as [hlt, hle] with [h]
  · have hsq : (lt M (isqrt B) :: Γ) ⊢[PRAAx] le (succ M * succ M) (isqrt B * isqrt B) :=
      Common.mul_le_mul hlt hlt
    exact lt_irrefl B _ (le_trans (le_trans h hsq) (isqrt_le B))
  · exact hle

/-- Logarithmic sharp short-window higher-power bound: for `1 ≤ A`, `A ≤ B`, and
`1 ≤ B ∸ A`, `blog Q_higher(A, B) ≤ (B ∸ A) · (isqrt B · succ (blog B))`. -/
theorem blog_short_higher_window_le (A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hab : Γ ⊢[PRAAx] le A B)
    (hw : Γ ⊢[PRAAx] le one (monus B A)) :
    Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight higherOnlyProfile A B zero))
      (monus B A * (isqrt B * succ (blog B))) := by
  have hb : Γ ⊢[PRAAx] le one B := le_trans ha hab
  have hraw : Γ ⊢[PRAAx] le (projectedProduct unitWeight higherOnlyProfile A B zero)
      (pw B (isqrt B * monus B A)) :=
    unweighted_short_higher_cost_le A B zero ha hab
  have h1 := blog_mono hraw
  have hE : Γ ⊢[PRAAx] le one (isqrt B * monus B A) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (one_le_isqrt_of_one_le B hb) hw)
  have h2 := blog_pw_le_mul_succ_blog (A := B) hE
  exact le_trans (le_trans h1 h2) (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))

-- ============================================================================
-- Section 2: Uniform endpoint caps on largeRootRange
-- ============================================================================

/-- On `largeRootRange`, `2 * rhCutoff < (2 * rhRoot + 1)²`. -/
theorem two_rhCutoff_lt_two_rhRoot_succ_sq :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      lt (num 2 * rhCutoff) (succ (num 2 * rhRoot) * succ (num 2 * rhRoot)) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hX : Δ ⊢[PRAAx] lt rhCutoff ((rhRoot + one) * (rhRoot + one)) :=
    lt_isqrt_succ_sq rhCutoff
  have h2X : Δ ⊢[PRAAx] lt (num 2 * rhCutoff) (num 2 * ((rhRoot + one) * (rhRoot + one))) :=
    le_trans (by ipra_le 1) (mul_le_mul_left (num 2) hX)
  have hH1 : Δ ⊢[PRAAx] le one rhRoot :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hsq : Δ ⊢[PRAAx] le (num 2 * ((rhRoot + one) * (rhRoot + one)))
      (succ (num 2 * rhRoot) * succ (num 2 * rhRoot)) := by
    have hH2 : Δ ⊢[PRAAx] le one (rhRoot * rhRoot) :=
      le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hH1 hH1)
    -- Direct algebraic comparison: 2(H+1)² = 2H² + 4H + 2 ≤ 4H² + 4H + 1 = (2H+1)² since 1 ≤ 2H².
    have h2ge : Δ ⊢[PRAAx] le (num 2) (num 2 * (rhRoot * rhRoot)) := by
      ipra_le sl hH2 + sl hH2
    have hadd : Δ ⊢[PRAAx] le (num 2 * (rhRoot * rhRoot) + num 4 * rhRoot + num 2)
        (num 4 * (rhRoot * rhRoot) + num 4 * rhRoot + one) := by
      have h1' : Δ ⊢[PRAAx] le (num 2) (num 2 * (rhRoot * rhRoot) + one) :=
        le_trans h2ge (le_add_right _ one)
      have h2' := add_le_add_left (num 2 * (rhRoot * rhRoot) + num 4 * rhRoot) h1'
      exact le_congr (by ipra_ring) (by ipra_ring) h2'
    have hs := succ_eq_add_one (Γ := Δ) (num 2 * rhRoot)
    exact le_congr (by ipra_ring) ((congrMul hs hs).eqTrans (by ipra_ring)).eqSymm hadd
  exact le_trans h2X hsq

/-- On `largeRootRange`, `isqrt (2 * rhCutoff) ≤ 2 * rhRoot`. -/
theorem isqrt_two_rhCutoff_le_two_rhRoot :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (isqrt (num 2 * rhCutoff)) (num 2 * rhRoot) :=
  isqrt_le_of_lt_succ_sq (num 2 * rhCutoff) (num 2 * rhRoot)
    two_rhCutoff_lt_two_rhRoot_succ_sq

/-- On `largeRootRange`, `2 * rhCutoff + 2 * rhRoot ≤ 2 * (2 * rhCutoff)`. -/
theorem short_endpoints_le_four_rhCutoff :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 2 * rhCutoff + num 2 * rhRoot) (num 2 * (num 2 * rhCutoff)) := by
  have h := le_of_lt two_rhRoot_lt_two_rhCutoff
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 2 * rhCutoff) h)

/-- On `largeRootRange`, `2 * rhCutoff + 2 * rhRoot < (2 * rhRoot + 1)²`. -/
theorem short_endpoints_lt_two_rhRoot_succ_sq :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      lt (num 2 * rhCutoff + num 2 * rhRoot) (succ (num 2 * rhRoot) * succ (num 2 * rhRoot)) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hX : Δ ⊢[PRAAx] lt rhCutoff ((rhRoot + one) * (rhRoot + one)) :=
    lt_isqrt_succ_sq rhCutoff
  have h2X : Δ ⊢[PRAAx] lt (num 2 * rhCutoff) (num 2 * ((rhRoot + one) * (rhRoot + one))) :=
    le_trans (by ipra_le 1) (mul_le_mul_left (num 2) hX)
  have hsum : Δ ⊢[PRAAx] lt (num 2 * rhCutoff + num 2 * rhRoot)
      (num 2 * ((rhRoot + one) * (rhRoot + one)) + num 2 * rhRoot) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 2 * rhRoot) h2X)
  have hH2 : Δ ⊢[PRAAx] le (num 2) rhRoot :=
    le_trans (by ipra_le 510998) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  -- Need 2H² + 6H + 2 ≤ 4H² + 4H + 1, i.e., 2H + 1 ≤ 2H². For H ≥ 2: 2H + 1 ≤ 2H + H ≤ 3H ≤ 4H ≤ 2H².
  have hdom : Δ ⊢[PRAAx] le (num 2 * rhRoot + one) (num 2 * (rhRoot * rhRoot)) := by
    have hH1 : Δ ⊢[PRAAx] le one rhRoot := le_trans Common.one_le_two hH2
    have h4H : Δ ⊢[PRAAx] le (num 4 * rhRoot) (num 2 * (rhRoot * rhRoot)) :=
      le_congr (by ipra_ring) (by ipra_ring)
        (mul_le_mul_left (num 2 * rhRoot) hH2)
    have h2H1 : Δ ⊢[PRAAx] le (num 2 * rhRoot + one) (num 4 * rhRoot) := by
      ipra_le sl hH1 + 𝔞 rhRoot
    exact le_trans h2H1 h4H
  have hcmp : Δ ⊢[PRAAx] le (num 2 * ((rhRoot + one) * (rhRoot + one)) + num 2 * rhRoot)
      (succ (num 2 * rhRoot) * succ (num 2 * rhRoot)) := by
    have hadd := add_le_add_left (num 2 * (rhRoot * rhRoot) + num 4 * rhRoot + one) hdom
    have hs := succ_eq_add_one (Γ := Δ) (num 2 * rhRoot)
    exact le_congr (by ipra_ring) ((congrMul hs hs).eqTrans (by ipra_ring)).eqSymm hadd
  exact le_trans hsum hcmp

/-- On `largeRootRange`, `isqrt (2 * rhCutoff + 2 * rhRoot) ≤ 2 * rhRoot`. -/
theorem isqrt_short_endpoints_le_two_rhRoot :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (isqrt (num 2 * rhCutoff + num 2 * rhRoot)) (num 2 * rhRoot) :=
  isqrt_le_of_lt_succ_sq (num 2 * rhCutoff + num 2 * rhRoot) (num 2 * rhRoot)
    short_endpoints_lt_two_rhRoot_succ_sq

/-- On `largeRootRange`, `succ (blog (2X + 2H)) ≤ 2 * (1 + blog (2X))`. -/
theorem blog_succ_short_endpoint_le :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (succ (blog (num 2 * rhCutoff + num 2 * rhRoot)))
        (num 2 * (num 1 + blog (num 2 * rhCutoff))) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let Y : PTm 1 := num 2 * rhCutoff
  have h1 : Δ ⊢[PRAAx] le (blog (Y + num 2 * rhRoot)) (blog (num 2 * Y)) :=
    blog_mono short_endpoints_le_four_rhCutoff
  have h2 : Δ ⊢[PRAAx] le (blog (num 2 * Y)) (blog (num 2) + blog Y + one) :=
    blog_mul_le_blog_add_one (num 2) Y
  have hb2 : Δ ⊢[PRAAx] le (blog (num 2)) one :=
    LeanProofs.IPRA.AnalyticNumberTheory.GRH.blog_le_of_le_pw
      (le_congr (.eqRefl (num 2)) (pw_one (num 2)).eqSymm (le_refl (num 2)))
  have h3 : Δ ⊢[PRAAx] le (succ (blog (Y + num 2 * rhRoot))) (num 2 + blog Y + one) := by
    have ht := le_trans (add_le_add_right one (le_trans h1 h2))
      (add_le_add_right one (add_le_add_right one (add_le_add_right (blog Y) hb2)))
    exact le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) ht
  have hb2_ge : Δ ⊢[PRAAx] le one (blog (num 2)) := by
    ipra_cases (zero_or_succ (blog (num 2))) as [hz, hs]
    · have hlt := LeanProofs.IPRA.AnalyticNumberTheory.GRH.lt_blog
        (Γ := (blog (num 2) ≐ zero) :: Δ) one
      have hlt2 : (blog (num 2) ≐ zero) :: Δ ⊢[PRAAx] lt (num 2) (num 2) :=
        lt_congr (.eqRefl (num 2))
          ((congrAp2 powF (congrSucc hz) (.eqRefl _)).eqTrans (pw_one (num 2))) hlt
      exact lt_irrefl (num 2) _ hlt2
    · exact le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _)
  have hX1 : Δ ⊢[PRAAx] le one rhCutoff := by ipra_le 𝔞 (var 0) + 99
  have hY2 : Δ ⊢[PRAAx] le (num 2) Y := by ipra_le [Y] sl hX1 + sl hX1
  have hbY : Δ ⊢[PRAAx] le one (blog Y) := le_trans hb2_ge (blog_mono hY2)
  exact le_trans h3 (le_congr (by ipra_ring) (by dsimp only [Y]; ipra_ring)
    (add_le_add_left (num 2 + blog Y) hbY))

/-- Left window `(X ∸ H, X)` higher-power bound on `largeRootRange`:
`4 * blog Q_higher(X ∸ H, X) ≤ 2H * (2H * succ (blog (2X)))`. -/
theorem blog_higher_short_left_X_le :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 4 * blog (projectedProduct unitWeight higherOnlyProfile
            (monus rhCutoff rhRoot) rhCutoff zero))
         (num 2 * rhRoot * (num 2 * rhRoot * succ (blog (num 2 * rhCutoff)))) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hH1 : Δ ⊢[PRAAx] le one rhRoot :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hlt := rhRoot_lt_rhCutoff
  have ha : Δ ⊢[PRAAx] le one (monus rhCutoff rhRoot) :=
    Common.one_le_monus_of_lt rhRoot rhCutoff hlt
  have hwid : Δ ⊢[PRAAx] monus rhCutoff (monus rhCutoff rhRoot) ≐ rhRoot :=
    monus_sub_eq (le_of_lt hlt)
  have hab : Δ ⊢[PRAAx] le (monus rhCutoff rhRoot) rhCutoff :=
    Common.monus_le_self rhCutoff rhRoot
  have hw1 : Δ ⊢[PRAAx] le one (monus rhCutoff (monus rhCutoff rhRoot)) :=
    le_congr (.eqRefl one) hwid.eqSymm hH1
  have hraw := blog_short_higher_window_le (monus rhCutoff rhRoot) rhCutoff ha hab hw1
  have hbl : Δ ⊢[PRAAx] le (succ (blog rhCutoff)) (succ (blog (num 2 * rhCutoff))) :=
    add_le_add_right one (blog_mono (by ipra_le 𝔞 rhCutoff))
    |> le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
  have hstep : Δ ⊢[PRAAx] le (blog (projectedProduct unitWeight higherOnlyProfile
        (monus rhCutoff rhRoot) rhCutoff zero))
      (rhRoot * (rhRoot * succ (blog (num 2 * rhCutoff)))) :=
    le_trans hraw (le_congr (congrMul hwid.eqSymm (.eqRefl _)) (.eqRefl _)
      (mul_le_mul_left rhRoot (mul_le_mul_left rhRoot hbl)))
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 4) hstep)

/-- Left window `(2X ∸ 2H, 2X)` higher-power bound on `largeRootRange`:
`blog Q_higher(2X ∸ 2H, 2X) ≤ 2H * (2H * succ (blog (2X)))`. -/
theorem blog_higher_short_left_2X_le :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (projectedProduct unitWeight higherOnlyProfile
            (monus (num 2 * rhCutoff) (num 2 * rhRoot)) (num 2 * rhCutoff) zero))
         (num 2 * rhRoot * (num 2 * rhRoot * succ (blog (num 2 * rhCutoff)))) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  have hH1 : Δ ⊢[PRAAx] le one rhRoot :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have h2H1 : Δ ⊢[PRAAx] le one (num 2 * rhRoot) := by ipra_le sl hH1 + 𝔞 rhRoot
  have hlt := two_rhRoot_lt_two_rhCutoff
  have ha : Δ ⊢[PRAAx] le one (monus (num 2 * rhCutoff) (num 2 * rhRoot)) :=
    Common.one_le_monus_of_lt (num 2 * rhRoot) (num 2 * rhCutoff) hlt
  have hwid : Δ ⊢[PRAAx]
      monus (num 2 * rhCutoff) (monus (num 2 * rhCutoff) (num 2 * rhRoot)) ≐ num 2 * rhRoot :=
    monus_sub_eq (le_of_lt hlt)
  have hab : Δ ⊢[PRAAx] le (monus (num 2 * rhCutoff) (num 2 * rhRoot)) (num 2 * rhCutoff) :=
    Common.monus_le_self (num 2 * rhCutoff) (num 2 * rhRoot)
  have hw1 : Δ ⊢[PRAAx] le one
      (monus (num 2 * rhCutoff) (monus (num 2 * rhCutoff) (num 2 * rhRoot))) :=
    le_congr (.eqRefl one) hwid.eqSymm h2H1
  have hraw := blog_short_higher_window_le
    (monus (num 2 * rhCutoff) (num 2 * rhRoot)) (num 2 * rhCutoff) ha hab hw1
  have hisq := isqrt_two_rhCutoff_le_two_rhRoot
  exact le_trans hraw (le_congr (congrMul hwid.eqSymm (.eqRefl _)) (.eqRefl _)
    (mul_le_mul_left (num 2 * rhRoot) (mul_le_mul_right _ hisq)))

/-- Budget lemma: `2H * succ (blog (2X)) ≤ H * (2 * (1 + blog (2X))²)`. -/
theorem short_higher_budget_le :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 2 * rhRoot * succ (blog (num 2 * rhCutoff)))
        (rhRoot * (num 2 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff))))) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let B : PTm 1 := num 1 + blog (num 2 * rhCutoff)
  have hB1 : Δ ⊢[PRAAx] le one B := le_add_right one (blog (num 2 * rhCutoff))
  have hBsq : Δ ⊢[PRAAx] le B (B * B) :=
    le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hB1)
  have hB_eq : Δ ⊢[PRAAx] succ (blog (num 2 * rhCutoff)) ≐ B :=
    (succ_eq_add_one _).eqTrans (add_comm _ one)
  exact le_congr (congrMul (.eqRefl _) hB_eq.eqSymm) (by dsimp only [B]; ipra_ring)
    (mul_le_mul_left (num 2 * rhRoot) hBsq)

-- ============================================================================
-- Section 3: Pure short-window factorial/LCM RiemannIPRA.RH endpoint
-- ============================================================================

/-- Combined non-prime, non-higher-power residual `blog L + blog E` of window `(A, B)`. -/
abbrev pureWindowRest (A B : PTm n) : PTm n :=
  blog (lcmLayersProduct (A * B) A) + blog (excessTail A B)

/-- **Pure Short-Window Factorial/LCM `RiemannIPRA.RH` Endpoint**:
unconditionally eliminates all four `higherOnlyProfile` terms from
`rh_of_short_window_exact_factorial_bounds`, leaving budget `63,990` on both
`hfwd` and `hbwd`. -/
theorem rh_of_short_window_pure_factorial_lcm_bounds
    (P_fwd P_bwd : PTm 1)
    (hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (fact (num 2 * rhCutoff * (num 2 * rhCutoff + num 2 * rhRoot))) +
          num 4 * pureWindowRest (monus rhCutoff rhRoot) rhCutoff)
         (num 4 * blog (fact (monus rhCutoff rhRoot * rhCutoff)) +
          pureWindowRest (num 2 * rhCutoff) (num 2 * rhCutoff + num 2 * rhRoot) +
          num 2 * rhRoot * P_fwd))
    (hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 4 * blog (fact (rhCutoff * (rhCutoff + rhRoot))) +
          pureWindowRest (monus (num 2 * rhCutoff) (num 2 * rhRoot)) (num 2 * rhCutoff))
         (blog (fact (monus (num 2 * rhCutoff) (num 2 * rhRoot) * (num 2 * rhCutoff))) +
          num 4 * pureWindowRest rhCutoff (rhCutoff + rhRoot) +
          num 2 * rhRoot * P_bwd))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le ((P_fwd + one) + num 2)
         (rhRoot * (num 63990 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le ((P_bwd + one) + one)
         (rhRoot * (num 63990 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let H : PTm 1 := rhRoot
  let Y : PTm 1 := num 2 * rhCutoff
  let K : PTm 1 := num 2 * rhRoot
  let PH : PTm 1 := num 2 * rhRoot * succ (blog Y)
  have hL_X := blog_higher_short_left_X_le
  have hL_2X := blog_higher_short_left_2X_le
  have hPH_bud := short_higher_budget_le
  have hfwd' : Δ ⊢[PRAAx]
      le (blog (fact (Y * (Y + K))) + num 4 * windowRest (monus X H) X)
         (num 4 * blog (fact (monus X H * X)) + windowRest Y (Y + K) + K * (P_fwd + PH)) := by
    have h1 := Common.add_le_add hfwd hL_X
    have hdrop := le_add_right (Γ := Δ)
      (num 4 * blog (fact (monus X H * X)) + pureWindowRest Y (Y + K) + K * (P_fwd + PH))
      (blog (projectedProduct unitWeight higherOnlyProfile Y (Y + K) zero))
    have h1' : Δ ⊢[PRAAx]
        le (blog (fact (Y * (Y + K))) + num 4 * windowRest (monus X H) X)
           (num 4 * blog (fact (monus X H * X)) + pureWindowRest Y (Y + K) + K * (P_fwd + PH)) :=
      le_congr
        (by dsimp only [X, Y, H, K, PH, windowRest, pureWindowRest]; ipra_ring)
        (by dsimp only [X, Y, H, K, PH, windowRest, pureWindowRest]; ipra_ring) h1
    exact le_trans h1'
      (le_congr (.eqRefl _) (by dsimp only [X, Y, H, K, PH, windowRest, pureWindowRest]; ipra_ring)
        hdrop)
  have hbwd' : Δ ⊢[PRAAx]
      le (num 4 * blog (fact (X * (X + H))) + windowRest (monus Y K) Y)
         (blog (fact (monus Y K * Y)) + num 4 * windowRest X (X + H) + K * (P_bwd + PH)) := by
    have h1 := Common.add_le_add hbwd hL_2X
    have hdrop := le_add_right (Γ := Δ)
      (blog (fact (monus Y K * Y)) + num 4 * pureWindowRest X (X + H) + K * (P_bwd + PH))
      (num 4 * blog (projectedProduct unitWeight higherOnlyProfile X (X + H) zero))
    have h1' : Δ ⊢[PRAAx]
        le (num 4 * blog (fact (X * (X + H))) + windowRest (monus Y K) Y)
           (blog (fact (monus Y K * Y)) + num 4 * pureWindowRest X (X + H) + K * (P_bwd + PH)) :=
      le_congr
        (by dsimp only [X, Y, H, K, PH, windowRest, pureWindowRest]; ipra_ring)
        (by dsimp only [X, Y, H, K, PH, windowRest, pureWindowRest]; ipra_ring) h1
    exact le_trans h1'
      (le_congr (.eqRefl _) (by dsimp only [X, Y, H, K, PH, windowRest, pureWindowRest]; ipra_ring)
        hdrop)
  have hbud_fwd' : Δ ⊢[PRAAx]
      le (((P_fwd + PH) + one) + num 2)
         (rhRoot * (num 63992 * ((num 1 + blog Y) * (num 1 + blog Y)))) :=
    le_congr (by dsimp only [Y, PH]; ipra_ring) (by dsimp only [Y, PH]; ipra_ring)
      (Common.add_le_add hbud_fwd hPH_bud)
  have hbud_bwd' : Δ ⊢[PRAAx]
      le (((P_bwd + PH) + one) + one)
         (rhRoot * (num 63992 * ((num 1 + blog Y) * (num 1 + blog Y)))) :=
    le_congr (by dsimp only [Y, PH]; ipra_ring) (by dsimp only [Y, PH]; ipra_ring)
      (Common.add_le_add hbud_bwd hPH_bud)
  exact rh_of_short_window_exact_factorial_bounds (P_fwd + PH) (P_bwd + PH)
    hfwd' hbwd' hbud_fwd' hbud_bwd'

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ShortWindowPureFactorialLcmRH
