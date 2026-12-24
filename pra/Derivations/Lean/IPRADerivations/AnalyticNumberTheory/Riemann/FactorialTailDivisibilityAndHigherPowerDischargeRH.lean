import IPRADerivations.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH

/-!
# Higher-Power Window Discharge and Exact Factorial-Tail Divisibility for `RiemannIPRA.RH`

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), building directly on Wave 28
(`ExactFactorialWindowAndPrimorialLayersRH`):

1. **Unconditional Higher-Power Window Discharge (`Q_higher(X, 2X)`)**:
   - `isqrt_succ_sq_ge`: `X ≤ (isqrt X + 1)^2`
   - `higher_dyadic_window_le`: `Q_higher(X, 2X) ≤ (2X)^{2 (isqrt X + 1) (2X)}` for `1 ≤ X`
   - `blog_higher_dyadic_window_le`: `blog Q_higher(X, 2X) ≤ X · (4 (isqrt X + 1) (blog(2X) + 1))`
   - `higher_dyadic_budget_le`: on `largeRootRange`, absorbs `blog Q_higher(X, 2X)`
     into `8` units of the `63,992` budget.

2. **Exact Divisibility & `blog` Sandwich for `E_tail(X, Y)` (`1 ≤ X ≤ Y`)**:
   - `excess_zero_of_gt_near`: for `prime q` and `X ≤ q`, `excess q (X * Y) Y X = 0`
   - `val_excess_tail_gt_near`: for `prime q` and `X < q`, `v_q(E_tail(X, Y)) = 0` (`X`-smooth)
   - `excess_term_lower` & `excess_term_upper`: termwise bounds at `b = q^{i+1}`
   - `sg_quo_eq_ltB` & `sum_sg_quo_eq_val_lcmu`: `∑_{i < X} sg(⌊X/q^{i+1}⌋) = v_q(lcmu X)`
   - `val_fact_pow_le_lcmu_pow_add_excess` & `val_excess_add_lcmu_le_fact_pow`:
     for all `1 ≤ X ≤ Y` and prime `q`:
     - `Y · v_q(X!) ≤ Y · v_q(lcmu X) + v_q(E_tail(X, Y))`
     - `v_q(E_tail(X, Y)) + v_q(lcmu X) ≤ Y · v_q(X!)`
   - `fact_pow_dvd_lcmu_pow_mul_excess` & `excess_mul_lcmu_dvd_fact_pow`:
     - `(X!)^Y ∣ (lcmu X)^Y · E_tail(X, Y)`
     - `E_tail(X, Y) · lcmu X ∣ (X!)^Y`
   - `fact_pow_le_lcmu_pow_mul_excess`, `excess_mul_lcmu_le_fact_pow`, and
     `blog_excess_tail_sandwich`.

3. **Upgraded `RiemannIPRA.RH` Endpoint**:
   - `rh_of_dyadic_factorial_lcm_pure_bounds`: unconditionally eliminates
     `higherOnlyProfile` from `rh_of_dyadic_factorial_lcm_layers_bounds`, reducing
     `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH` purely to `blog((X · 2X)!)`
     vs `blog(lcmLayersProduct (X · 2X) X) + blog(E_tail(X, 2X))` with budget `63,984`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.FactorialTailDivisibilityAndHigherPowerDischargeRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP prime_of_isP subst_val lt_pw pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto
  (lcmu lcmu_pos pw_val_le_of_pos le_val_of_pow_le val_le_of_lt_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm (excess excess_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
  (projectedProduct projected_positive higherOnlyProfile excessOnlyProfile excess_only_profile_at)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (ltB inst2_ltB count_lt legendre_fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrimorialPrimePowerDefectAndThetaRH (val_pow_eq)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
  (blog_add_le_blog_mul blog_mul_le_blog_add_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
  (unitWeight unweighted_higher_cost_le blog_pw_le_mul_succ_blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH
  (lcmLayersProduct projectedProduct_unitWeight_pos val_projectedProduct_unitWeight
   rh_of_dyadic_factorial_lcm_layers_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Abbreviation for the unweighted excess tail product `∏_{p ≤ Y} p^{excess p (X·Y) Y X}`. -/
abbrev excessTail (X Y : PTm n) : PTm n :=
  projectedProduct unitWeight excessOnlyProfile X Y zero

private theorem one_le_of_pos' {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl one) h.eqSymm (Common.one_le_succ (pred a))

private theorem pos_mul' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  Combinatorics.Binomial.pos_mul ha hb

-- ============================================================================
-- Section 1: Unconditional higher-power window discharge Q_higher(X, 2X)
-- ============================================================================

/-- `X ≤ (isqrt X + 1)^2` for every `X`. -/
theorem isqrt_succ_sq_ge (X : PTm n) :
    Γ ⊢[PRAAx] le X (succ (isqrt X) * succ (isqrt X)) :=
  le_congr (.eqRefl X)
    (congrMul (succ_eq_add_one (isqrt X)).eqSymm (succ_eq_add_one (isqrt X)).eqSymm)
    (le_of_lt (lt_isqrt_succ_sq X))

/-- Higher-power dyadic window bound: `Q_higher(X, 2X) ≤ (2X)^{2 (isqrt X + 1) (2X)}` for `1 ≤ X`. -/
theorem higher_dyadic_window_le (X : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (projectedProduct unitWeight higherOnlyProfile X (num 2 * X) zero)
      (pw (num 2 * X) (two * (succ (isqrt X) * (num 2 * X)))) :=
  unweighted_higher_cost_le X (num 2 * X) (succ (isqrt X)) hx (by ipra_le sl hx + 𝔞 X)
    (isqrt_succ_sq_ge X)

/-- Logarithmic higher-power dyadic window bound:
`blog Q_higher(X, 2X) ≤ X · (4 (isqrt X + 1) (blog(2X) + 1))` for `1 ≤ X`. -/
theorem blog_higher_dyadic_window_le (X : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (blog (projectedProduct unitWeight higherOnlyProfile X (num 2 * X) zero))
      (X * (num 4 * succ (isqrt X) * succ (blog (num 2 * X)))) := by
  have h1 := blog_mono (higher_dyadic_window_le X hx)
  have hE : Γ ⊢[PRAAx] le one (two * (succ (isqrt X) * (num 2 * X))) := by
    have hX1 : Γ ⊢[PRAAx] le one (num 2 * X) := by ipra_le sl hx + 𝔞 X
    have hS1 : Γ ⊢[PRAAx] le one (succ (isqrt X)) := Common.one_le_succ (isqrt X)
    have hM1 : Γ ⊢[PRAAx] le one (succ (isqrt X) * (num 2 * X)) :=
      le_congr (one_mul one) (.eqRefl _) (le_mul_mono hS1 hX1)
    exact le_congr (one_mul one) (.eqRefl _) (le_mul_mono Common.one_le_two hM1)
  have h2 := blog_pw_le_mul_succ_blog (A := num 2 * X) hE
  exact le_trans (le_trans h1 h2) (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))

/-- On `largeRootRange`, the higher-power dyadic window fits inside `8` units of the `63,992` budget. -/
theorem higher_dyadic_budget_le :
    ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (num 4 * succ rhRoot * succ (blog (num 2 * rhCutoff)))
        (rhRoot * (num 8 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff))))) := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let B : PTm 1 := num 1 + blog (num 2 * rhCutoff)
  have hr1 : Δ ⊢[PRAAx] le one rhRoot :=
    le_trans (by ipra_le 510999) (Prf.hyp0 : Δ ⊢[PRAAx] largeRootRange)
  have hsr : Δ ⊢[PRAAx] le (succ rhRoot) (num 2 * rhRoot) := by
    ipra_le sl hr1
  have h4 : Δ ⊢[PRAAx] le (num 4 * succ rhRoot) (num 8 * rhRoot) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 4) hsr)
  have hB1 : Δ ⊢[PRAAx] le one B := le_add_right one (blog (num 2 * rhCutoff))
  have hBsq : Δ ⊢[PRAAx] le B (B * B) :=
    le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hB1)
  have hB_eq : Δ ⊢[PRAAx] succ (blog (num 2 * rhCutoff)) ≐ B :=
    (succ_eq_add_one _).eqTrans (add_comm _ one)
  have hstep1 : Δ ⊢[PRAAx] le (num 4 * succ rhRoot * succ (blog (num 2 * rhCutoff)))
      (num 8 * rhRoot * B) :=
    le_congr (congrMul (.eqRefl _) hB_eq.eqSymm) (.eqRefl _) (mul_le_mul_right B h4)
  exact le_trans hstep1
    (le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) (mul_le_mul_left (num 8 * rhRoot) hBsq))

-- ============================================================================
-- Section 2: Exact divisibility & blog sandwich for E_tail(X, Y)
-- ============================================================================

/-- For `prime q` and `X ≤ q`, every excess term `⌊XY / q^{i+1}⌋ ∸ Y` vanishes. -/
theorem excess_zero_of_gt_near (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hXq : Γ ⊢[PRAAx] le X q) :
    Γ ⊢[PRAAx] excess q (X * Y) Y X ≐ zero := by
  refine sum_zero_of_bounded FactorialLcm.excessBody (pairT (pairT q (X * Y)) Y) X ?_
  ipra_enter [_hi] with [hq, hXq] using [subst_pairT]
  ipra_scope i _ Δ shifting [X, Y, q]
  have hq1 : Δ ⊢[PRAAx] le one q' := le_trans Common.one_le_two hq.andE₁
  have hpow_ge_q : Δ ⊢[PRAAx] le q' (pw q' (succ i)) :=
    le_congr (pw_one q') (.eqRefl _) (pw_le_pw_exp hq1 (Common.one_le_succ i))
  have hpow_pos : Δ ⊢[PRAAx] pw q' (succ i) ≐ succ (pred (pw q' (succ i))) :=
    Common.pos_of_one_le (pw_one_le hq1 (succ i))
  have hXY_le : Δ ⊢[PRAAx] le (X' * Y') (pw q' (succ i) * Y') :=
    mul_le_mul_right Y' (le_trans hXq hpow_ge_q)
  have hq_le_Y : Δ ⊢[PRAAx] le (quo (X' * Y') (pw q' (succ i))) Y' :=
    Common.mul_cancel_le (pw_one_le hq1 (succ i)) (le_trans (Division.mul_quo_le hpow_pos) hXY_le)
  exact (excess_at q' (X' * Y') Y' i).eqTrans hq_le_Y

/-- `E_tail(X, Y)` is `X`-smooth: `v_q(E_tail(X, Y)) = 0` for every prime `q > X`. -/
theorem val_excess_tail_gt_near (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hXq : Γ ⊢[PRAAx] lt X q) :
    Γ ⊢[PRAAx] val q (excessTail X Y) ≐ zero := by
  have hv := (val_projectedProduct_unitWeight excessOnlyProfile X Y q hq).eqTrans
    (congrMul (excess_only_profile_at X Y q) (.eqRefl _))
  exact hv.eqTrans
    ((congrMul (excess_zero_of_gt_near X Y q hq (le_of_lt hXq)) (.eqRefl _)).eqTrans (zero_mul _))

/-- Termwise lower bound: `Y · (⌊X/b⌋ ∸ 1) ≤ ⌊XY/b⌋ ∸ Y` for `b ≥ 1`. -/
theorem excess_term_lower (X Y b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (Y * monus (quo X b) one) (monus (quo (X * Y) b) Y) := by
  have hb_pos := Common.pos_of_one_le hb
  ipra_cases (zero_or_succ (quo X b)) as [hz, hs] with [hb, hb_pos]
  · have h0 : _ ⊢[PRAAx] Y * monus (quo X b) one ≐ zero :=
      (congrMul (.eqRefl Y) ((congrMonus hz (.eqRefl one)).eqTrans (zero_monus one))).eqTrans
        (mul_zero Y)
    exact le_congr h0.eqSymm (.eqRefl _) (zero_le _)
  · have h1 : _ ⊢[PRAAx] le one (quo X b) :=
      le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ (pred (quo X b)))
    have hmul : _ ⊢[PRAAx] le (b * (Y * quo X b)) (X * Y) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right Y (Division.mul_quo_le hb_pos))
    have hq_ge : _ ⊢[PRAAx] le (Y * quo X b) (quo (X * Y) b) :=
      Division.le_quo_of_mul_le hb_pos hmul
    have hadd : ((quo X b ≐ succ (pred (quo X b))) :: Γ) ⊢[PRAAx]
        le (Y * monus (quo X b) one + Y) (Y * quo X b) := by
      have he := eq_add_of_le h1
      have hd : ((quo X b ≐ succ (pred (quo X b))) :: Γ) ⊢[PRAAx]
          Y * monus (quo X b) one + Y ≐ Y * quo X b := by
        have hstep : ((quo X b ≐ succ (pred (quo X b))) :: Γ) ⊢[PRAAx]
            Y * (one + monus (quo X b) one) ≐ Y + Y * monus (quo X b) one :=
          (mul_add Y one _).eqTrans (congrAdd (Common.mul_one_right Y) (.eqRefl _))
        exact (add_comm _ Y).eqTrans (hstep.eqSymm.eqTrans (congrMul (.eqRefl Y) he.eqSymm))
      exact le_congr hd.eqSymm (.eqRefl _) (le_refl _)
    have hsum := le_trans hadd hq_ge
    have hY_le : ((quo X b ≐ succ (pred (quo X b))) :: Γ) ⊢[PRAAx] le Y (quo (X * Y) b) :=
      le_trans (le_add_left Y _) hsum
    exact le_of_add_le_add_right (c := Y)
      (le_congr (.eqRefl _) ((eq_add_of_le hY_le).eqTrans (add_comm Y _)) hsum)

/-- Termwise upper bound: `(⌊XY/b⌋ ∸ Y) + sg(⌊X/b⌋) ≤ Y · ⌊X/b⌋` for `b ≥ 1`, `Y ≥ 1`. -/
theorem excess_term_upper (X Y b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le (monus (quo (X * Y) b) Y + sg (quo X b)) (Y * quo X b) := by
  have hb_pos := Common.pos_of_one_le hb
  ipra_cases (zero_or_succ (quo X b)) as [hz, hs] with [hb, hb_pos, hy]
  · let Δ0 : List (Fm PTm n) := (quo X b ≐ zero) :: Γ
    have hlt : Δ0 ⊢[PRAAx] lt X b := by
      have hdm := div_mod_eq (Γ := Δ0) X b
      have hr := (div_mod_at (Γ := Δ0) (x := X) hb_pos).andE₂
      have he : Δ0 ⊢[PRAAx] X ≐ rem X b :=
        hdm.eqTrans ((congrAdd ((congrMul (.eqRefl b) hz).eqTrans (mul_zero b)) (.eqRefl _)).eqTrans
          (zero_add _))
      exact lt_congr he.eqSymm (.eqRefl b) hr
    have hmul_lt : Δ0 ⊢[PRAAx] lt (X * Y) (b * Y) := by
      have h1 : Δ0 ⊢[PRAAx] le (succ X * Y) (b * Y) := mul_le_mul_right Y hlt
      have h2 : Δ0 ⊢[PRAAx] lt (X * Y) (succ X * Y) :=
        le_congr (succ_eq_add_one (X * Y)).eqSymm (succ_mul X Y).eqSymm
          (add_le_add_left (X * Y) hy)
      exact lt_of_lt_of_le h2 h1
    have hq_lt : Δ0 ⊢[PRAAx] lt (quo (X * Y) b) Y := Division.quo_lt_of_lt_mul hb_pos hmul_lt
    have hm0 : Δ0 ⊢[PRAAx] monus (quo (X * Y) b) Y ≐ zero := le_of_lt hq_lt
    have hsg0 : Δ0 ⊢[PRAAx] sg (quo X b) ≐ zero :=
      (Probability.MedianCounts.congrSg hz).eqTrans Algebra.CubeRootTwo.sg_zero
    have hl0 : Δ0 ⊢[PRAAx] monus (quo (X * Y) b) Y + sg (quo X b) ≐ zero :=
      (congrAdd hm0 hsg0).eqTrans (zero_add zero)
    exact le_congr hl0.eqSymm (.eqRefl _) (zero_le _)
  · let Δ1 : List (Fm PTm n) := (quo X b ≐ succ (pred (quo X b))) :: Γ
    have hsg1 : Δ1 ⊢[PRAAx] sg (quo X b) ≐ one :=
      (Probability.MedianCounts.congrSg hs).eqTrans (Algebra.CubeRootTwo.sg_succ _)
    have hdm := div_mod_eq (Γ := Δ1) X b
    have hr := (div_mod_at (Γ := Δ1) (x := X) hb_pos).andE₂
    have hrem_lt : Δ1 ⊢[PRAAx] lt (rem X b * Y) (b * Y) := by
      have h1 : Δ1 ⊢[PRAAx] le (succ (rem X b) * Y) (b * Y) := mul_le_mul_right Y hr
      have h2 : Δ1 ⊢[PRAAx] lt (rem X b * Y) (succ (rem X b) * Y) :=
        le_congr (succ_eq_add_one (rem X b * Y)).eqSymm (succ_mul (rem X b) Y).eqSymm
          (add_le_add_left (rem X b * Y) hy)
      exact lt_of_lt_of_le h2 h1
    have hXY_lt : Δ1 ⊢[PRAAx] lt (X * Y) (b * (Y * quo X b + Y)) := by
      have hexp : Δ1 ⊢[PRAAx] X * Y ≐ b * (Y * quo X b) + rem X b * Y :=
        (congrMul hdm (.eqRefl Y)).eqTrans (by ipra_ring)
      have hrh : Δ1 ⊢[PRAAx] b * (Y * quo X b) + b * Y ≐ b * (Y * quo X b + Y) :=
        (mul_add b (Y * quo X b) Y).eqSymm
      have hadd_lt : Δ1 ⊢[PRAAx] lt (b * (Y * quo X b) + rem X b * Y) (b * (Y * quo X b) + b * Y) :=
        le_congr (add_succ (b * (Y * quo X b)) (rem X b * Y)) (.eqRefl _)
          (add_le_add_left (b * (Y * quo X b)) hrem_lt)
      exact lt_congr hexp.eqSymm hrh hadd_lt
    have hq_lt : Δ1 ⊢[PRAAx] lt (quo (X * Y) b) (Y * quo X b + Y) :=
      Division.quo_lt_of_lt_mul hb_pos hXY_lt
    have hmon : Δ1 ⊢[PRAAx] le (monus (quo (X * Y) b) Y + one) (Y * quo X b) := by
      have hsle : Δ1 ⊢[PRAAx] le (succ (quo (X * Y) b)) (Y * quo X b + Y) := hq_lt
      ipra_cases (le_total Y (quo (X * Y) b)) as [geY, ltY] with [hsle]
      · have he := eq_add_of_le geY
        have h : (le Y (quo (X * Y) b) :: Δ1) ⊢[PRAAx]
            monus (quo (X * Y) b) Y + one + Y ≐ succ (quo (X * Y) b) :=
          (by ipra_ring : (le Y (quo (X * Y) b) :: Δ1) ⊢[PRAAx]
            monus (quo (X * Y) b) Y + one + Y ≐
            succ (Y + monus (quo (X * Y) b) Y)).eqTrans (congrSucc he.eqSymm)
        exact le_of_add_le_add_right (c := Y) (le_congr h.eqSymm (.eqRefl _) hsle)
      · have hz' : _ ⊢[PRAAx] monus (quo (X * Y) b) Y ≐ zero := ltY
        have h1Y : Δ1 ⊢[PRAAx] le one (Y * quo X b) :=
          le_congr (one_mul one) (.eqRefl _)
            (le_mul_mono hy (le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _)))
        exact le_congr ((congrAdd hz' (.eqRefl one)).eqTrans (zero_add one)).eqSymm (.eqRefl _) h1Y.wk
    exact le_congr (congrAdd (.eqRefl _) hsg1.eqSymm) (.eqRefl _) hmon

/-- For a prime `q`, `sg(⌊X / q^{i+1}⌋) = [i < v_q(lcmu X)]`. -/
theorem sg_quo_eq_ltB (q X i : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] sg (quo X (pw q (succ i))) ≐ inst2 ltB i (val q (lcmu X)) := by
  have hb1 : Γ ⊢[PRAAx] le one (pw q (succ i)) := pw_one_le (le_trans Common.one_le_two hq.andE₁) _
  have hb_pos := Common.pos_of_one_le hb1
  rw [inst2_ltB]
  ipra_cases (lt_or_le i (val q (lcmu X))) as [inside, outside] with [hq, hb1, hb_pos]
  · have hsmall : _ ⊢[PRAAx] le (pw q (succ i)) X :=
      le_trans (pw_le_pw_exp (le_trans Common.one_le_two hq.andE₁) inside)
        (pw_val_le_of_pos hq (Common.pos_of_one_le (le_trans (Common.one_le_succ i) inside)))
    have hq1 : _ ⊢[PRAAx] le one (quo X (pw q (succ i))) :=
      Division.le_quo_of_mul_le hb_pos (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hsmall)
    exact ((Probability.MedianCounts.congrSg (monus_zero _).eqSymm).eqTrans
      (Totatives.sg_lt hq1)).eqTrans (Totatives.sg_lt inside).eqSymm
  · let Δ1 : List (Fm PTm n) := le (val q (lcmu X)) i :: Γ
    have hzero : Δ1 ⊢[PRAAx] quo X (pw q (succ i)) ≐ zero := by
      ipra_cases (zero_or_succ (quo X (pw q (succ i)))) as [hz, hs] with [hq, hb_pos, outside]
      · exact hz
      · have hbig : _ ⊢[PRAAx] le (pw q (succ i)) X :=
          le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
            (mul_le_mul_left _ (le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _))))
            (Division.mul_quo_le hb_pos)
        exact not_succ_le_self i _ (le_trans (le_val_of_pow_le hq hbig) outside)
    exact (Probability.MedianCounts.congrSg hzero).eqTrans
      ((Algebra.CubeRootTwo.sg_zero).eqTrans (Totatives.sg_le outside).eqSymm)

/-- Body of `∑_{i < m} sg(⌊X / q^{i+1}⌋)`. -/
def sgQuoBody : PTm 2 :=
  sg (quo (sndT (var 1)) (pw (fstT (var 1)) (succ (var 0))))

theorem sgQuoBody_at (q X i : PTm n) :
    Γ ⊢[PRAAx] inst2 sgQuoBody i (pairT q X) ≐ sg (quo X (pw q (succ i))) := by
  ipra_eval! [sgQuoBody, pw, quo]

/-- `∑_{i < X} sg(⌊X / q^{i+1}⌋) = v_q(lcmu X)` for every prime `q` and every `X`. -/
theorem sum_sg_quo_eq_val_lcmu (q X : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] ap2 (sumF sgQuoBody) X (pairT q X) ≐ val q (lcmu X) := by
  have hbound : Γ ⊢[PRAAx] le (val q (lcmu X)) X :=
    val_le_of_lt_pow hq (lt_of_le_of_lt (le_succ_self X) (lt_pw hq.andE₁ (succ X)))
  have hcongr : Γ ⊢[PRAAx] ap2 (sumF sgQuoBody) X (pairT q X) ≐
      ap2 (sumF ltB) X (val q (lcmu X)) := by
    refine sum_congr_bounded sgQuoBody ltB (pairT q X) (val q (lcmu X)) X ?_
    ipra_enter [_hi] with [hq] using [subst_pairT, subst_val, lcmu]
    exact (sgQuoBody_at _ _ _).eqTrans (sg_quo_eq_ltB _ _ _ hq)
  exact hcongr.eqTrans (count_lt hbound)

private theorem term_monus_add_sg (a : PTm n) :
    Γ ⊢[PRAAx] monus a one + sg a ≐ a := by
  ipra_cases (zero_or_succ a) as [hz, hs]
  · exact (congrAdd ((congrMonus hz (.eqRefl one)).eqTrans (zero_monus one))
      ((Probability.MedianCounts.congrSg hz).eqTrans Algebra.CubeRootTwo.sg_zero)).eqTrans
      ((zero_add zero).eqTrans hz.eqSymm)
  · have h1 := eq_add_of_le (le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ (pred a)))
    exact (congrAdd (.eqRefl _) ((Probability.MedianCounts.congrSg hs).eqTrans
      (Algebra.CubeRootTwo.sg_succ _))).eqTrans ((add_comm _ one).eqTrans h1.eqSymm)

/-- Prefix induction proving both summed valuation bounds simultaneously. -/
private theorem prefix_val_bounds (X Y q m : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hy : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx]
      le (Y * ap2 (sumF qB') m (pairT q X))
        (Y * ap2 (sumF sgQuoBody) m (pairT q X) + excess q (X * Y) Y m) ⋏
      le (excess q (X * Y) Y m + ap2 (sumF sgQuoBody) m (pairT q X))
        (Y * ap2 (sumF qB') m (pairT q X)) := by
  ipra_induct m (by exact ⟨le_QF _ _, le_QF _ _⟩)
    using [subst_ap2, subst_pairT, FactorialLcm.subst_excess]
  · have hs1 := sum_zero (Γ := Γ) qB' (pairT q X)
    have hs2 := sum_zero (Γ := Γ) sgQuoBody (pairT q X)
    have hs3 := sum_zero (Γ := Γ) FactorialLcm.excessBody (pairT (pairT q (X * Y)) Y)
    have hl1 : Γ ⊢[PRAAx] Y * ap2 (sumF qB') zero (pairT q X) ≐ zero :=
      (congrMul (.eqRefl Y) hs1).eqTrans (mul_zero Y)
    have hr1 : Γ ⊢[PRAAx]
        Y * ap2 (sumF sgQuoBody) zero (pairT q X) + excess q (X * Y) Y zero ≐ zero :=
      (congrAdd ((congrMul (.eqRefl Y) hs2).eqTrans (mul_zero Y)) hs3).eqTrans (zero_add zero)
    have hl2 : Γ ⊢[PRAAx]
        excess q (X * Y) Y zero + ap2 (sumF sgQuoBody) zero (pairT q X) ≐ zero :=
      (congrAdd hs3 hs2).eqTrans (zero_add zero)
    exact .andI (le_congr hl1.eqSymm hr1.eqSymm (le_refl zero))
      (le_congr hl2.eqSymm hl1.eqSymm (le_refl zero))
  · ipra_step [ih] with [hq, hy]
      using [subst_ap2, subst_pairT, FactorialLcm.subst_excess]
    ipra_scope i _ Δ shifting [X, Y, q]
    have hb1 : Δ ⊢[PRAAx] le one (pw q' (succ i)) :=
      pw_one_le (le_trans Common.one_le_two hq.andE₁) _
    have hsQ : Δ ⊢[PRAAx] ap2 (sumF qB') (succ i) (pairT q' X') ≐
        ap2 (sumF qB') i (pairT q' X') + quo X' (pw q' (succ i)) :=
      (sum_succ' qB' i _).eqTrans (congrAdd (.eqRefl _) (qB'_at i q' X'))
    have hsS : Δ ⊢[PRAAx] ap2 (sumF sgQuoBody) (succ i) (pairT q' X') ≐
        ap2 (sumF sgQuoBody) i (pairT q' X') + sg (quo X' (pw q' (succ i))) :=
      (sum_succ' sgQuoBody i _).eqTrans (congrAdd (.eqRefl _) (sgQuoBody_at q' X' i))
    have hsE : Δ ⊢[PRAAx] excess q' (X' * Y') Y' (succ i) ≐
        excess q' (X' * Y') Y' i + monus (quo (X' * Y') (pw q' (succ i))) Y' :=
      (sum_succ' FactorialLcm.excessBody i _).eqTrans (congrAdd (.eqRefl _) (excess_at q' _ Y' i))
    have hlo_t := excess_term_lower X' Y' (pw q' (succ i)) hb1
    have hhi_t := excess_term_upper X' Y' (pw q' (succ i)) hb1 hy
    have hsplit := term_monus_add_sg (Γ := Δ) (quo X' (pw q' (succ i)))
    have hmul_t : Δ ⊢[PRAAx] Y' * quo X' (pw q' (succ i)) ≐
        Y' * monus (quo X' (pw q' (succ i))) one + Y' * sg (quo X' (pw q' (succ i))) :=
      (congrMul (.eqRefl Y') hsplit.eqSymm).eqTrans (mul_add Y' _ _)
    have hlo_term : Δ ⊢[PRAAx] le (Y' * quo X' (pw q' (succ i)))
        (Y' * sg (quo X' (pw q' (succ i))) + monus (quo (X' * Y') (pw q' (succ i))) Y') :=
      le_congr hmul_t.eqSymm (add_comm _ _) (add_le_add_right _ hlo_t)
    have h1 : Δ ⊢[PRAAx]
        le (Y' * ap2 (sumF qB') (succ i) (pairT q' X'))
          (Y' * ap2 (sumF sgQuoBody) (succ i) (pairT q' X') + excess q' (X' * Y') Y' (succ i)) := by
      have hl : Δ ⊢[PRAAx] Y' * ap2 (sumF qB') (succ i) (pairT q' X') ≐
          Y' * ap2 (sumF qB') i (pairT q' X') + Y' * quo X' (pw q' (succ i)) :=
        (congrMul (.eqRefl Y') hsQ).eqTrans (mul_add Y' _ _)
      have hr : Δ ⊢[PRAAx]
          (Y' * ap2 (sumF sgQuoBody) i (pairT q' X') + excess q' (X' * Y') Y' i) +
            (Y' * sg (quo X' (pw q' (succ i))) + monus (quo (X' * Y') (pw q' (succ i))) Y') ≐
          Y' * ap2 (sumF sgQuoBody) (succ i) (pairT q' X') + excess q' (X' * Y') Y' (succ i) := by
        have hstep := congrAdd ((congrMul (.eqRefl Y') hsS).eqTrans (mul_add Y' _ _)) hsE
        exact (by ipra_ring : _ ⊢[PRAAx] _ ≐ _).eqTrans hstep.eqSymm
      exact le_congr hl.eqSymm hr (Common.add_le_add ih.andE₁ hlo_term)
    have h2 : Δ ⊢[PRAAx]
        le (excess q' (X' * Y') Y' (succ i) + ap2 (sumF sgQuoBody) (succ i) (pairT q' X'))
          (Y' * ap2 (sumF qB') (succ i) (pairT q' X')) := by
      have hr : Δ ⊢[PRAAx] Y' * ap2 (sumF qB') i (pairT q' X') + Y' * quo X' (pw q' (succ i)) ≐
          Y' * ap2 (sumF qB') (succ i) (pairT q' X') :=
        ((congrMul (.eqRefl Y') hsQ).eqTrans (mul_add Y' _ _)).eqSymm
      have hl : Δ ⊢[PRAAx]
          excess q' (X' * Y') Y' (succ i) + ap2 (sumF sgQuoBody) (succ i) (pairT q' X') ≐
          (excess q' (X' * Y') Y' i + ap2 (sumF sgQuoBody) i (pairT q' X')) +
            (monus (quo (X' * Y') (pw q' (succ i))) Y' + sg (quo X' (pw q' (succ i)))) :=
        (congrAdd hsE hsS).eqTrans (by ipra_ring)
      exact le_congr hl.eqSymm hr (Common.add_le_add ih.andE₂ hhi_t)
    exact .andI h1 h2

/-- Prime-valuation lower bound for `E_tail(X, Y)`:
`Y · v_q(X!) ≤ Y · v_q(lcmu X) + v_q(E_tail(X, Y))` for `1 ≤ X ≤ Y` and prime `q`. -/
theorem val_fact_pow_le_lcmu_pow_add_excess (X Y q : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] le (Y * val q (fact X)) (Y * val q (lcmu X) + val q (excessTail X Y)) := by
  have hy := le_trans hx hxy
  ipra_cases (lt_or_le X q) as [big, small] with [hq, hx, hxy, hy]
  · let Δ0 : List (Fm PTm n) := lt X q :: Γ
    have h0 : Δ0 ⊢[PRAAx] Y * val q (fact X) ≐ zero := by
      have hf : Δ0 ⊢[PRAAx] val q (fact X) ≐ zero := by
        refine (legendre_fact hq X).eqTrans ?_
        refine sum_zero_of_bounded qB' (pairT q X) X ?_
        ipra_enter [_hi] with [hq, big] using [subst_pairT]
        ipra_scope i _ Δ shifting [X, q]
        have hq1 : Δ ⊢[PRAAx] le one q' := le_trans Common.one_le_two hq.andE₁
        have hpow : Δ ⊢[PRAAx] lt X' (pw q' (succ i)) :=
          lt_of_lt_of_le big (le_congr (pw_one q') (.eqRefl _) (pw_le_pw_exp hq1 (Common.one_le_succ i)))
        have hq_lt : Δ ⊢[PRAAx] lt (quo X' (pw q' (succ i))) one :=
          Division.quo_lt_of_lt_mul (Common.pos_of_one_le (pw_one_le hq1 (succ i)))
            (lt_congr (.eqRefl X') (Common.mul_one_right _).eqSymm hpow)
        exact (qB'_at i q' X').eqTrans (le_antisymm (Order.le_of_lt_succ hq_lt) (zero_le _))
      exact (congrMul (.eqRefl Y) hf).eqTrans (mul_zero Y)
    exact le_congr h0.eqSymm (.eqRefl _) (zero_le _)
  · have hqY := le_trans small hxy
    have hpf := (prefix_val_bounds X Y q X hq hy).andE₁
    have hvF := legendre_fact hq X
    have hvL := sum_sg_quo_eq_val_lcmu q X hq
    have hvE := (val_projectedProduct_unitWeight excessOnlyProfile X Y q hq).eqTrans
      ((congrMul (excess_only_profile_at X Y q) (Totatives.sg_lt (Order.lt_succ_of_le hqY))).eqTrans
        (Common.mul_one_right _))
    exact le_congr (congrMul (.eqRefl Y) hvF.eqSymm)
      (congrAdd (congrMul (.eqRefl Y) hvL) hvE.eqSymm) hpf

/-- Prime-valuation upper bound for `E_tail(X, Y)`:
`v_q(E_tail(X, Y)) + v_q(lcmu X) ≤ Y · v_q(X!)` for `1 ≤ X ≤ Y` and prime `q`. -/
theorem val_excess_add_lcmu_le_fact_pow (X Y q : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] le (val q (excessTail X Y) + val q (lcmu X)) (Y * val q (fact X)) := by
  have hy := le_trans hx hxy
  ipra_cases (lt_or_le X q) as [big, small] with [hq, hx, hxy, hy]
  · have hvE := val_excess_tail_gt_near X Y q hq big
    have hvL := LcmUpto.val_zero_of_lt_prime hq big
    exact le_congr ((congrAdd hvE hvL).eqTrans (zero_add zero)).eqSymm (.eqRefl _) (zero_le _)
  · have hqY := le_trans small hxy
    have hpf := (prefix_val_bounds X Y q X hq hy).andE₂
    have hvF := legendre_fact hq X
    have hvL := sum_sg_quo_eq_val_lcmu q X hq
    have hvE := (val_projectedProduct_unitWeight excessOnlyProfile X Y q hq).eqTrans
      ((congrMul (excess_only_profile_at X Y q) (Totatives.sg_lt (Order.lt_succ_of_le hqY))).eqTrans
        (Common.mul_one_right _))
    exact le_congr (congrAdd hvE.eqSymm hvL) (congrMul (.eqRefl Y) hvF.eqSymm) hpf

/-- Exact integer divisibility lower bound: `(X!)^Y ∣ (lcmu X)^Y · E_tail(X, Y)` for `1 ≤ X ≤ Y`. -/
theorem fact_pow_dvd_lcmu_pow_mul_excess (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] dvd (pw (fact X) Y) (pw (lcmu X) Y * excessTail X Y) := by
  have hL_pos := pw_pos' (fact_pos (Γ := Γ) X) Y
  have hR_pos := pos_mul' (pw_pos' (lcmu_pos X) Y)
    (projectedProduct_unitWeight_pos (Γ := Γ) excessOnlyProfile X Y)
  refine dvd_of_all_val_le hL_pos hR_pos (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let Xs := Syn.shift X
  let Ys := Syn.shift Y
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hxs : Δ ⊢[PRAAx] le one Xs := by
    simpa only [Xs, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      using (Order.shift_le hx).wk
  have hxys : Δ ⊢[PRAAx] le Xs Ys := (Order.shift_le hxy).wk
  have hl_eq : Syn.shift (pw (fact X) Y) = pw (fact Xs) Ys := by
    simp [Xs, Ys, Syn.shift, pw, fact, subst_ap2]
  have hr_eq : Syn.shift (pw (lcmu X) Y * excessTail X Y) =
      pw (lcmu Xs) Ys * excessTail Xs Ys := by
    simp [Xs, Ys, Syn.shift, pw, lcmu, excessTail, projectedProduct, subst_ap2, subst_pairT]
  rw [hl_eq, hr_eq]
  have hvl := val_pow_eq hq (fact_pos (Γ := Δ) Xs) Ys
  have hvr := (ValuationMul.val_mul hq (pw_pos' (lcmu_pos Xs) Ys)
      (projectedProduct_unitWeight_pos (Γ := Δ) excessOnlyProfile Xs Ys)).eqTrans
    (congrAdd (val_pow_eq hq (lcmu_pos Xs) Ys) (.eqRefl _))
  exact le_congr hvl.eqSymm hvr.eqSymm (val_fact_pow_le_lcmu_pow_add_excess Xs Ys (var 0) hxs hxys hq)

/-- Exact integer divisibility upper bound: `E_tail(X, Y) · lcmu X ∣ (X!)^Y` for `1 ≤ X ≤ Y`. -/
theorem excess_mul_lcmu_dvd_fact_pow (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] dvd (excessTail X Y * lcmu X) (pw (fact X) Y) := by
  have hL_pos := pos_mul' (projectedProduct_unitWeight_pos (Γ := Γ) excessOnlyProfile X Y) (lcmu_pos X)
  have hR_pos := pw_pos' (fact_pos (Γ := Γ) X) Y
  refine dvd_of_all_val_le hL_pos hR_pos (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let Xs := Syn.shift X
  let Ys := Syn.shift Y
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have hxs : Δ ⊢[PRAAx] le one Xs := by
    simpa only [Xs, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      using (Order.shift_le hx).wk
  have hxys : Δ ⊢[PRAAx] le Xs Ys := (Order.shift_le hxy).wk
  have hl_eq : Syn.shift (excessTail X Y * lcmu X) = excessTail Xs Ys * lcmu Xs := by
    simp [Xs, Ys, Syn.shift, lcmu, excessTail, projectedProduct, subst_ap2, subst_pairT]
  have hr_eq : Syn.shift (pw (fact X) Y) = pw (fact Xs) Ys := by
    simp [Xs, Ys, Syn.shift, pw, fact, subst_ap2]
  rw [hl_eq, hr_eq]
  have hvl := ValuationMul.val_mul hq
    (projectedProduct_unitWeight_pos (Γ := Δ) excessOnlyProfile Xs Ys) (lcmu_pos Xs)
  have hvr := val_pow_eq hq (fact_pos (Γ := Δ) Xs) Ys
  exact le_congr hvl.eqSymm hvr.eqSymm (val_excess_add_lcmu_le_fact_pow Xs Ys (var 0) hxs hxys hq)

/-- Order lower bound: `(X!)^Y ≤ (lcmu X)^Y · E_tail(X, Y)` for `1 ≤ X ≤ Y`. -/
theorem fact_pow_le_lcmu_pow_mul_excess (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] le (pw (fact X) Y) (pw (lcmu X) Y * excessTail X Y) :=
  dvd_le_of_pos (fact_pow_dvd_lcmu_pow_mul_excess X Y hx hxy)
    (pos_mul' (pw_pos' (lcmu_pos X) Y)
      (projectedProduct_unitWeight_pos (Γ := Γ) excessOnlyProfile X Y))

/-- Order upper bound: `E_tail(X, Y) · lcmu X ≤ (X!)^Y` for `1 ≤ X ≤ Y`. -/
theorem excess_mul_lcmu_le_fact_pow (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] le (excessTail X Y * lcmu X) (pw (fact X) Y) :=
  dvd_le_of_pos (excess_mul_lcmu_dvd_fact_pow X Y hx hxy) (pw_pos' (fact_pos (Γ := Γ) X) Y)

/-- Two-sided `blog` sandwich for `E_tail(X, Y)` in terms of `(X!)^Y` and `lcmu X`:
- `blog((X!)^Y) ≤ blog((lcmu X)^Y) + blog(E_tail(X, Y)) + 1`
- `blog(E_tail(X, Y)) + blog(lcmu X) ≤ blog((X!)^Y)`. -/
theorem blog_excess_tail_sandwich (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx]
      le (blog (pw (fact X) Y)) (blog (pw (lcmu X) Y) + blog (excessTail X Y) + one) ⋏
      le (blog (excessTail X Y) + blog (lcmu X)) (blog (pw (fact X) Y)) := by
  have h1 := le_trans (blog_mono (fact_pow_le_lcmu_pow_mul_excess X Y hx hxy))
    (blog_mul_le_blog_add_one (Γ := Γ) (pw (lcmu X) Y) (excessTail X Y))
  have hE1 := projected_positive (Γ := Γ) unitWeight excessOnlyProfile X Y zero
  have hL1 := one_le_of_pos' (Γ := Γ) (lcmu_pos X)
  have h2 := le_trans (blog_add_le_blog_mul hE1 hL1)
    (blog_mono (excess_mul_lcmu_le_fact_pow X Y hx hxy))
  exact .andI h1 h2

-- ============================================================================
-- Section 3: Upgraded RiemannIPRA.RH endpoint (higherOnlyProfile discharged)
-- ============================================================================

/-- **Pure factorial-LCM-tail `RiemannIPRA.RH` endpoint**:
unconditionally eliminates `higherOnlyProfile` from
`rh_of_dyadic_factorial_lcm_layers_bounds` by absorbing `blog Q_higher(X, 2X)`
into `8` units of the `63,992` budget, leaving budget `63,984` purely on
`blog((X · 2X)!)` vs `blog(lcmLayersProduct (X · 2X) X) + blog(excessTail X (2X))`. -/
theorem rh_of_dyadic_factorial_lcm_pure_bounds
    (P1 P2 P3 : PTm 1)
    (h1 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (rhCutoff * blog (pri (num 2 * rhCutoff)) +
          (blog (lcmLayersProduct (rhCutoff * (num 2 * rhCutoff)) rhCutoff) +
           blog (excessTail rhCutoff (num 2 * rhCutoff))))
        (blog (fact (rhCutoff * (num 2 * rhCutoff))) + rhCutoff * P1))
    (h2 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (fact (rhCutoff * (num 2 * rhCutoff))))
        (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)) +
         (blog (lcmLayersProduct (rhCutoff * (num 2 * rhCutoff)) rhCutoff) +
          blog (excessTail rhCutoff (num 2 * rhCutoff))) +
         rhCutoff * P2))
    (h3 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)) +
          (blog (lcmLayersProduct (rhCutoff * (num 2 * rhCutoff)) rhCutoff) +
           blog (excessTail rhCutoff (num 2 * rhCutoff))))
        (blog (fact (rhCutoff * (num 2 * rhCutoff))) + rhCutoff * P3))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (P1 + one + P2)
        (rhRoot * (num 63984 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le ((P3 + one) + one)
        (rhRoot * (num 63984 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let Y : PTm 1 := num 2 * rhCutoff
  let L : PTm 1 := lcmLayersProduct (X * Y) X
  let H : PTm 1 := projectedProduct unitWeight higherOnlyProfile X Y zero
  let E : PTm 1 := excessTail X Y
  let PH : PTm 1 := num 4 * succ rhRoot * succ (blog Y)
  have hx : Δ ⊢[PRAAx] le one rhCutoff := by ipra_le 𝔞 (var 0) + 99
  have hH_le : Δ ⊢[PRAAx] le (blog H) (X * PH) := blog_higher_dyadic_window_le rhCutoff hx
  have hPH_bud : Δ ⊢[PRAAx] le PH (rhRoot * (num 8 * ((num 1 + blog Y) * (num 1 + blog Y)))) :=
    higher_dyadic_budget_le
  have h1' : Δ ⊢[PRAAx] le (X * blog (pri Y) + (blog L + blog H + blog E))
      (blog (fact (X * Y)) + X * (P1 + PH)) :=
    le_congr (by dsimp only [X, Y, L, H, E, PH, excessTail]; ipra_ring)
      (by dsimp only [X, Y, L, H, E, PH, excessTail]; ipra_ring)
      (Common.add_le_add h1 hH_le)
  have h2' : Δ ⊢[PRAAx] le (blog (fact (X * Y)))
      (X * (blog (pri X) + blog (pri X)) + (blog L + blog H + blog E) + X * P2) :=
    le_trans h2 (le_congr (.eqRefl _) (by dsimp only [X, Y, L, H, E, PH, excessTail]; ipra_ring)
      (le_add_right (X * (blog (pri X) + blog (pri X)) + (blog L + blog E) + X * P2) (blog H)))
  have h3' : Δ ⊢[PRAAx] le (X * (blog (pri X) + blog (pri X)) + (blog L + blog H + blog E))
      (blog (fact (X * Y)) + X * (P3 + PH)) :=
    le_congr (by dsimp only [X, Y, L, H, E, PH, excessTail]; ipra_ring)
      (by dsimp only [X, Y, L, H, E, PH, excessTail]; ipra_ring)
      (Common.add_le_add h3 hH_le)
  have hbud_fwd' : Δ ⊢[PRAAx] le ((P1 + PH) + one + P2)
      (rhRoot * (num 63992 * ((num 1 + blog Y) * (num 1 + blog Y)))) :=
    le_congr (by dsimp only [Y, PH]; ipra_ring) (by dsimp only [Y, PH]; ipra_ring)
      (Common.add_le_add hbud_fwd hPH_bud)
  have hbud_bwd' : Δ ⊢[PRAAx] le (((P3 + PH) + one) + one)
      (rhRoot * (num 63992 * ((num 1 + blog Y) * (num 1 + blog Y)))) :=
    le_congr (by dsimp only [Y, PH]; ipra_ring) (by dsimp only [Y, PH]; ipra_ring)
      (Common.add_le_add hbud_bwd hPH_bud)
  exact rh_of_dyadic_factorial_lcm_layers_bounds (P1 + PH) P2 (P3 + PH) h1' h2' h3' hbud_fwd' hbud_bwd'

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.FactorialTailDivisibilityAndHigherPowerDischargeRH
