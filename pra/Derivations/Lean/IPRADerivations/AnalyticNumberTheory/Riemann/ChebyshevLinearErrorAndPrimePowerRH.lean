import IPRADerivations.AnalyticNumberTheory.Riemann.ChebyshevRatioRH

/-!
# Linear Chebyshev Error and Prime-Power Splitting Endpoints for `RiemannIPRA.RH`

Standalone strengthening outside `GRH/` (zero `GRH/` file imports) of the literal
ordinary-RH endpoint `ChebyshevRatioRH.lean`:

1. **Unconditional `blog(lcmu)` Discharge Below `isqrt(t + 100) < 511,000`**:
   - `eight_cutoff_le_price_of_isqrt_lt`: `8 * (t + 100) ≤ lcmuPrice t` on `isqrt(t + 100) < 511000`.
   - `lcmuForwardBits_of_eight_cutoff_le_price` & `lcmuBackwardBits_of_eight_cutoff_le_price`:
     both `blog(lcmu)` dyadic bounds hold unconditionally whenever `8 * cutoff ≤ lcmuPrice`.
   - `lcmuForwardBits_of_isqrt_lt` & `lcmuBackwardBits_of_isqrt_lt`:
     discharged directly on `isqrt(t + 100) < 511000`.
   - `rh_of_large_lcmu_blog_bounds` & `rh_of_classical_large_lcmu_blog_bounds`:
     reduce `RiemannIPRA.RH` to `lcmuForwardBits` / `lcmuBackwardBits` on `largeRootRange` alone
     (strictly weaker than the exponential `lcmuRatio*` hypotheses).

2. **Symmetric Linear Chebyshev Approximation → Dyadic Doubling Cancellation**:
   - `scaled_dyadic_double_absd_le`: `|D f_{2n} - 2 M| ≤ E_{2n}` and `|D f_n - M| ≤ E_n`
     imply `D |f_{2n} - 2 f_n| ≤ E_{2n} + 2 E_n`.
   - `dyadic_double_bounds_of_scaled_linear_approx`: cancelling `D ≥ 1` yields both signed
     doubling bounds `f_{2n} ≤ 2 f_n + P` and `2 f_n ≤ f_{2n} + P`.
   - `rh_of_scaled_chebyshev_linear_bounds` & `rh_of_classical_scaled_chebyshev_linear_bounds`:
     reduce `RiemannIPRA.RH` directly to a linear rational-slope approximation
     `|D · blog(lcmu x) - C · x| ≤ E` on `largeRootRange`.

3. **Splitting Off Higher Prime Powers (`ψ(x) - θ(x)`) with Explicit `63,994` Margin**:
   - `lcmuPrice_splits_prime_power_allowance`:
     `6 · √n · (1 + b(2n)) + 63,994 · √n · (1 + b(2n))² ≤ lcmuPrice t`.
   - `rh_of_theta_linear_and_power_defect`: reduces `RiemannIPRA.RH` to a prime-power defect
     bound `|blog(lcmu x) - θ_bits(x)| ≤ 2 √n (1 + b(2n))` plus a linear Chebyshev approximation
     for `θ_bits` with allowance `63,994 · √n · (1 + b(2n))²`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevLinearErrorAndPrimePowerRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le le_absd_l le_absd_r absd_symm absd_congr absd_triangle absd_scale_eq absd_add)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (cutoffTm blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
  (lcmuPrice rhCutoff rhRoot largeRootRange allowPoly1
   lcmuForwardBits lcmuBackwardBits
   rh_of_lcmu_blog_bounds blog_lcmu_le_four_mul allowPoly1_cutoff_lower)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)

variable {k : ℕ} {Γ : List (Fm PTm k)}

-- ============================================================================
-- Section 1: Unconditional blog(lcmu) discharge below isqrt < 511,000
-- ============================================================================

/-- Whenever `isqrt(t + 100) < 511,000`, `8 * (t + 100) ≤ lcmuPrice t`. -/
theorem eight_cutoff_le_price_of_isqrt_lt (t : PTm k)
    (h : Γ ⊢[PRAAx] lt (isqrt (cutoffTm t)) (num 511 * num 1000)) :
    Γ ⊢[PRAAx] le (num 8 * cutoffTm t) (lcmuPrice t) := by
  have hr1 : Γ ⊢[PRAAx] le one (isqrt (cutoffTm t)) :=
    Isqrt.le_of_sq_le (by ipra_le 𝔞 t + 99)
  have hlt : Γ ⊢[PRAAx]
      lt (cutoffTm t) ((isqrt (cutoffTm t) + one) * (isqrt (cutoffTm t) + one)) :=
    lt_isqrt_succ_sq (cutoffTm t)
  have hA := allowPoly1_cutoff_lower (Γ := Γ) t
  unfold lcmuPrice
  ipra_le 8 * sl hlt + 8 * 𝔞 (isqrt (cutoffTm t)) * sl h + 8 * sl hr1 +
    𝔞 (isqrt (cutoffTm t)) * sl hA + 7984 * 𝔞 (isqrt (cutoffTm t)) + 8

/-- `lcmuForwardBits` holds unconditionally whenever `8 * cutoff ≤ lcmuPrice`. -/
theorem lcmuForwardBits_of_eight_cutoff_le_price (t : PTm k)
    (h : Γ ⊢[PRAAx] le (num 8 * cutoffTm t) (lcmuPrice t)) :
    Γ ⊢[PRAAx]
      le (blog (lcmu (num 2 * cutoffTm t)))
         ((blog (lcmu (cutoffTm t)) + blog (lcmu (cutoffTm t))) + lcmuPrice t) := by
  have hhi := blog_lcmu_le_four_mul (Γ := Γ) (num 2 * cutoffTm t)
  have h1 : Γ ⊢[PRAAx] le (blog (lcmu (num 2 * cutoffTm t))) (lcmuPrice t) :=
    le_trans hhi (by ipra_le sl h)
  exact le_trans h1 (le_add_left (lcmuPrice t) _)

/-- `lcmuBackwardBits` holds unconditionally whenever `8 * cutoff ≤ lcmuPrice`. -/
theorem lcmuBackwardBits_of_eight_cutoff_le_price (t : PTm k)
    (h : Γ ⊢[PRAAx] le (num 8 * cutoffTm t) (lcmuPrice t)) :
    Γ ⊢[PRAAx]
      le (blog (lcmu (cutoffTm t)) + blog (lcmu (cutoffTm t)))
         (blog (lcmu (num 2 * cutoffTm t)) + lcmuPrice t) := by
  have hlo := blog_lcmu_le_four_mul (Γ := Γ) (cutoffTm t)
  have h1 : Γ ⊢[PRAAx] le (blog (lcmu (cutoffTm t)) + blog (lcmu (cutoffTm t))) (lcmuPrice t) :=
    le_trans (Common.add_le_add hlo hlo) (by ipra_le sl h)
  exact le_trans h1 (le_add_left (lcmuPrice t) _)

/-- Unconditional `lcmuForwardBits` on `isqrt(t + 100) < 511,000`. -/
theorem lcmuForwardBits_of_isqrt_lt (t : PTm k)
    (h : Γ ⊢[PRAAx] lt (isqrt (cutoffTm t)) (num 511 * num 1000)) :
    Γ ⊢[PRAAx]
      le (blog (lcmu (num 2 * cutoffTm t)))
         ((blog (lcmu (cutoffTm t)) + blog (lcmu (cutoffTm t))) + lcmuPrice t) :=
  lcmuForwardBits_of_eight_cutoff_le_price t (eight_cutoff_le_price_of_isqrt_lt t h)

/-- Unconditional `lcmuBackwardBits` on `isqrt(t + 100) < 511,000`. -/
theorem lcmuBackwardBits_of_isqrt_lt (t : PTm k)
    (h : Γ ⊢[PRAAx] lt (isqrt (cutoffTm t)) (num 511 * num 1000)) :
    Γ ⊢[PRAAx]
      le (blog (lcmu (cutoffTm t)) + blog (lcmu (cutoffTm t)))
         (blog (lcmu (num 2 * cutoffTm t)) + lcmuPrice t) :=
  lcmuBackwardBits_of_eight_cutoff_le_price t (eight_cutoff_le_price_of_isqrt_lt t h)

/-- `RiemannIPRA.RH` from the two `blog(lcmu)` inequalities on `largeRootRange` alone
(strictly weaker than `ChebyshevRatioRH.rh_of_large_lcmu_ratio_bounds`). -/
theorem rh_of_large_lcmu_blog_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[PRAAx] largeRootRange ⟶ lcmuForwardBits)
    (backward : ([] : List (Fm PTm 1)) ⊢[PRAAx] largeRootRange ⟶ lcmuBackwardBits) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have hfwd : ([] : List (Fm PTm 1)) ⊢[PRAAx] lcmuForwardBits :=
    .orE (lt_or_le rhRoot (num 511 * num 1000))
      (lcmuForwardBits_of_isqrt_lt (var 0) Prf.hyp0)
      (.impE forward.wk Prf.hyp0)
  have hbwd : ([] : List (Fm PTm 1)) ⊢[PRAAx] lcmuBackwardBits :=
    .orE (lt_or_le rhRoot (num 511 * num 1000))
      (lcmuBackwardBits_of_isqrt_lt (var 0) Prf.hyp0)
      (.impE backward.wk Prf.hyp0)
  exact rh_of_lcmu_blog_bounds hfwd hbwd

/-- Classical-PRA version of `rh_of_large_lcmu_blog_bounds`. -/
theorem rh_of_classical_large_lcmu_blog_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] largeRootRange ⟶ lcmuForwardBits)
    (backward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] largeRootRange ⟶ lcmuBackwardBits) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_large_lcmu_blog_bounds
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)

-- ============================================================================
-- Section 2: Symmetric linear Chebyshev approximation -> dyadic doubling
-- ============================================================================

/-- Scaled dyadic-doubling cancellation:
`|D f_{2n} - 2 M| ≤ E_{2n}` and `|D f_n - M| ≤ E_n` imply
`D |f_{2n} - 2 f_n| ≤ E_{2n} + 2 E_n`. -/
theorem scaled_dyadic_double_absd_le {D f_2n f_n M E_2n E_n : PTm k}
    (h2n : Γ ⊢[PRAAx] le (absd (D * f_2n) (num 2 * M)) E_2n)
    (hn : Γ ⊢[PRAAx] le (absd (D * f_n) M) E_n) :
    Γ ⊢[PRAAx] le (D * absd f_2n (f_n + f_n)) (E_2n + num 2 * E_n) := by
  have hsc : Γ ⊢[PRAAx] D * absd f_2n (f_n + f_n) ≐ absd (D * f_2n) (D * (f_n + f_n)) :=
    (absd_scale_eq D f_2n (f_n + f_n)).eqSymm
  have hdbl : Γ ⊢[PRAAx] D * (f_n + f_n) ≐ num 2 * (D * f_n) := by ipra_ring
  have htri : Γ ⊢[PRAAx]
      le (absd (D * f_2n) (num 2 * (D * f_n)))
         (absd (D * f_2n) (num 2 * M) + absd (num 2 * M) (num 2 * (D * f_n))) :=
    absd_triangle (D * f_2n) (num 2 * M) (num 2 * (D * f_n))
  have h2nd : Γ ⊢[PRAAx]
      absd (num 2 * M) (num 2 * (D * f_n)) ≐ num 2 * absd (D * f_n) M :=
    (absd_symm (num 2 * M) (num 2 * (D * f_n))).eqTrans (absd_scale_eq (num 2) (D * f_n) M)
  have hsum : Γ ⊢[PRAAx]
      le (absd (D * f_2n) (num 2 * M) + num 2 * absd (D * f_n) M) (E_2n + num 2 * E_n) :=
    Common.add_le_add h2n (mul_le_mul_left (num 2) hn)
  exact le_trans
    (le_congr (hsc.eqTrans (absd_congr (.eqRefl (D * f_2n)) hdbl)).eqSymm
      (congrAdd (.eqRefl _) h2nd) htri)
    hsum

/-- Both signed dyadic-doubling inequalities follow from a single scaled linear approximation. -/
theorem dyadic_double_bounds_of_scaled_linear_approx {D f_2n f_n M E_2n E_n P : PTm k}
    (hD : Γ ⊢[PRAAx] le one D)
    (h2n : Γ ⊢[PRAAx] le (absd (D * f_2n) (num 2 * M)) E_2n)
    (hn : Γ ⊢[PRAAx] le (absd (D * f_n) M) E_n)
    (hbud : Γ ⊢[PRAAx] le (E_2n + num 2 * E_n) (D * P)) :
    Γ ⊢[PRAAx] le f_2n ((f_n + f_n) + P) ⋏ le (f_n + f_n) (f_2n + P) := by
  have hDabs := scaled_dyadic_double_absd_le h2n hn
  have habs : Γ ⊢[PRAAx] le (absd f_2n (f_n + f_n)) P :=
    mul_le_cancel_at (Common.pos_of_one_le hD) (le_trans hDabs hbud)
  exact .andI
    (le_trans (le_absd_l f_2n (f_n + f_n)) (add_le_add_left (f_n + f_n) habs))
    (le_trans (le_absd_r f_2n (f_n + f_n)) (add_le_add_left f_2n habs))

/-- `RiemannIPRA.RH` from a single scaled linear Chebyshev approximation
`|D · blog(lcmu x) - C · x| ≤ E` on `largeRootRange` (`C / D` approximates `1 / log 2`). -/
theorem rh_of_scaled_chebyshev_linear_bounds (C D E_lo E_hi : PTm 1)
    (hD : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] le one D)
    (hlo : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * blog (lcmu rhCutoff)) (C * rhCutoff)) E_lo)
    (hhi : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * blog (lcmu (num 2 * rhCutoff))) (C * (num 2 * rhCutoff))) E_hi)
    (hbud : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (E_hi + num 2 * E_lo) (D * lcmuPrice (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have hhi' : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * blog (lcmu (num 2 * rhCutoff))) (num 2 * (C * rhCutoff))) E_hi :=
    le_congr (absd_congr (.eqRefl _) (by ipra_ring :
      ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] C * (num 2 * rhCutoff) ≐ num 2 * (C * rhCutoff)))
      (.eqRefl E_hi) hhi
  have hboth := dyadic_double_bounds_of_scaled_linear_approx hD hhi' hlo hbud
  exact rh_of_large_lcmu_blog_bounds (.impI (.andE₁ hboth)) (.impI (.andE₂ hboth))

/-- Classical-PRA version of `rh_of_scaled_chebyshev_linear_bounds`. -/
theorem rh_of_classical_scaled_chebyshev_linear_bounds (C D E_lo E_hi : PTm 1)
    (hD : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx] le one D)
    (hlo : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (absd (D * blog (lcmu rhCutoff)) (C * rhCutoff)) E_lo)
    (hhi : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (absd (D * blog (lcmu (num 2 * rhCutoff))) (C * (num 2 * rhCutoff))) E_hi)
    (hbud : ([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx]
      le (E_hi + num 2 * E_lo) (D * lcmuPrice (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have lift : ∀ {a b : PTm 1},
      (([largeRootRange] : List (Fm PTm 1)) ⊢[CPRAAx] le a b) →
      (([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] le a b) := fun {a b} h =>
    Prf.impE (qf_conservative (φ := largeRootRange ⟶ le a b) ⟨le_QF _ _, le_QF _ _⟩ (.impI h)).wk Prf.hyp0
  exact rh_of_scaled_chebyshev_linear_bounds C D E_lo E_hi
    (lift hD) (lift hlo) (lift hhi) (lift hbud)

-- ============================================================================
-- Section 3: Splitting off higher prime powers (psi - theta) with 63,994 margin
-- ============================================================================

/-- Splits `lcmuPrice t = 64,000 · √n · (1 + b(2n))²` into `6 · √n · (1 + b(2n))` for
the `ψ - θ` higher-prime-power defect plus `63,994 · √n · (1 + b(2n))²` for `θ`. -/
theorem lcmuPrice_splits_prime_power_allowance (t : PTm k) :
    Γ ⊢[PRAAx]
      le (num 6 * isqrt (cutoffTm t) * (num 1 + blog (num 2 * cutoffTm t)) +
          isqrt (cutoffTm t) *
            (num 63994 * ((num 1 + blog (num 2 * cutoffTm t)) *
              (num 1 + blog (num 2 * cutoffTm t)))))
         (lcmuPrice t) := by
  have hL1 : Γ ⊢[PRAAx] le one (num 1 + blog (num 2 * cutoffTm t)) :=
    le_add_right one (blog (num 2 * cutoffTm t))
  have hLsq : Γ ⊢[PRAAx]
      le (num 1 + blog (num 2 * cutoffTm t))
         ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t))) := by
    have hm1 : Γ ⊢[PRAAx]
        (num 1 + blog (num 2 * cutoffTm t)) * one ≐ (num 1 + blog (num 2 * cutoffTm t)) := by
      ipra_ring
    exact le_congr hm1 (.eqRefl _) (mul_le_mul_left _ hL1)
  have hterm : Γ ⊢[PRAAx]
      le (num 6 * isqrt (cutoffTm t) * (num 1 + blog (num 2 * cutoffTm t)))
         (num 6 * isqrt (cutoffTm t) *
           ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t)))) :=
    mul_le_mul_left _ hLsq
  have hsum := add_le_add_right
    (isqrt (cutoffTm t) *
      (num 63994 * ((num 1 + blog (num 2 * cutoffTm t)) *
        (num 1 + blog (num 2 * cutoffTm t)))))
    hterm
  have hrhs : Γ ⊢[PRAAx]
      num 6 * isqrt (cutoffTm t) *
          ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t))) +
        isqrt (cutoffTm t) *
          (num 63994 * ((num 1 + blog (num 2 * cutoffTm t)) *
            (num 1 + blog (num 2 * cutoffTm t))))
        ≐ lcmuPrice t := by
    unfold lcmuPrice allowPoly1
    ipra_ring
  exact le_congr (.eqRefl _) hrhs hsum

/-- `RiemannIPRA.RH` from a higher-prime-power defect bound `|blog(lcmu x) - θ_bits(x)| ≤ 2 √n (1 + b(2n))`
plus a scaled linear Chebyshev approximation for `θ_bits` within `63,994 · √n · (1 + b(2n))²`. -/
theorem rh_of_theta_linear_and_power_defect (theta_lo theta_hi C D E_lo E_hi : PTm 1)
    (hdef_lo : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (blog (lcmu rhCutoff)) theta_lo)
         (num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))))
    (hdef_hi : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (blog (lcmu (num 2 * rhCutoff))) theta_hi)
         (num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))))
    (hD : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] le one D)
    (hlo : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * theta_lo) (C * rhCutoff)) E_lo)
    (hhi : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * theta_hi) (C * (num 2 * rhCutoff))) E_hi)
    (hbud : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (E_hi + num 2 * E_lo)
         (D * (rhRoot * (num 63994 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have hhi' : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (D * theta_hi) (num 2 * (C * rhCutoff))) E_hi :=
    le_congr (absd_congr (.eqRefl _) (by ipra_ring :
      ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] C * (num 2 * rhCutoff) ≐ num 2 * (C * rhCutoff)))
      (.eqRefl E_hi) hhi
  have hth_abs : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd theta_hi (theta_lo + theta_lo))
         (rhRoot * (num 63994 * ((num 1 + blog (num 2 * rhCutoff)) *
           (num 1 + blog (num 2 * rhCutoff))))) :=
    mul_le_cancel_at (Common.pos_of_one_le hD)
      (le_trans (scaled_dyadic_double_absd_le hhi' hlo) hbud)
  have htri1 := absd_triangle (Γ := [largeRootRange]) (blog (lcmu (num 2 * rhCutoff))) theta_hi
    (blog (lcmu rhCutoff) + blog (lcmu rhCutoff))
  have htri2 := absd_triangle (Γ := [largeRootRange]) theta_hi (theta_lo + theta_lo)
    (blog (lcmu rhCutoff) + blog (lcmu rhCutoff))
  have h2def : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (theta_lo + theta_lo) (blog (lcmu rhCutoff) + blog (lcmu rhCutoff)))
         (num 2 * (num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff)))) := by
    have hadd := Common.add_le_add hdef_lo hdef_lo
    have hsym := absd_symm (Γ := [largeRootRange]) (blog (lcmu rhCutoff)) theta_lo
    have h1 := Foundations.NaturalDistance.absd_add (Γ := [largeRootRange]) theta_lo theta_lo
      (blog (lcmu rhCutoff)) (blog (lcmu rhCutoff))
    have h2 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
        absd theta_lo (blog (lcmu rhCutoff)) + absd theta_lo (blog (lcmu rhCutoff))
          ≐ absd (blog (lcmu rhCutoff)) theta_lo + absd (blog (lcmu rhCutoff)) theta_lo :=
      congrAdd hsym.eqSymm hsym.eqSymm
    have h3 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
        num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) +
          num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))
          ≐ num 2 * (num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))) := by ipra_ring
    exact le_trans (le_congr (.eqRefl _) h2 h1) (le_congr (.eqRefl _) h3 hadd)
  have htotal : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (absd (blog (lcmu (num 2 * rhCutoff))) (blog (lcmu rhCutoff) + blog (lcmu rhCutoff)))
         (lcmuPrice (var 0)) := by
    have hrearr : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
        num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) +
          (rhRoot * (num 63994 * ((num 1 + blog (num 2 * rhCutoff)) *
            (num 1 + blog (num 2 * rhCutoff)))) +
          num 2 * (num 2 * rhRoot * (num 1 + blog (num 2 * rhCutoff))))
          ≐ num 6 * rhRoot * (num 1 + blog (num 2 * rhCutoff)) +
            rhRoot * (num 63994 * ((num 1 + blog (num 2 * rhCutoff)) *
              (num 1 + blog (num 2 * rhCutoff)))) := by ipra_ring
    have hstep := le_trans (le_trans htri1 (Common.add_le_add hdef_hi
      (le_trans htri2 (Common.add_le_add hth_abs h2def))))
      (le_congr hrearr.eqSymm (.eqRefl _) (lcmuPrice_splits_prime_power_allowance (var 0)))
    exact hstep
  have hfwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] lcmuForwardBits :=
    le_trans (le_absd_l _ _) (add_le_add_left _ htotal)
  have hbwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx] lcmuBackwardBits :=
    le_trans (le_absd_r _ _) (add_le_add_left _ htotal)
  exact rh_of_large_lcmu_blog_bounds (.impI hfwd) (.impI hbwd)

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevLinearErrorAndPrimePowerRH
