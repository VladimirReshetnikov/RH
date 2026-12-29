import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Signed volume comparisons, completion budgets, and class-one charge settlement

Pure `Foundations/` module (only `Core/` imports; zero `Analysis/`,
`AnalyticNumberTheory/`, or `GRH/` imports) extracting and generalizing:
1. Signed upper/lower volume cancellation and original rank-fraction budgets
   (`TerminalSignedComparison`).
2. Auxiliary-form completion budgets and long-form height reduction
   (`TerminalLongFormBudget`).
3. Class-one charge settlement, `32/33` and `5/6` rank-fraction bounds, and
   the three-halves-to-ten-loss bound (`TerminalRateClassNecessary.charges`,
   `TerminalRateClassScalar.{fraction, settle, cutoff_of_scalar}`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Signed upper/lower volume cancellation and rank-fraction budgets
-- ============================================================================

def upperVolume (r H U t s vp vm gp gm e : PTm n) : Fm PTm n :=
  le (vp + r * t + two * r * gm) (vm + r * H + r * s + r * U + two * r * gp + e)

def lowerVolume (r v H U vp vm gp gm e : PTm n) : Fm PTm n :=
  le (v * H + two * r * gp + vm) (vp + num 9 * v * U + two * r * gm + e)

/-- Cancel the common signed volume and gain, retaining the exact codimension term. -/
theorem retained_volume_comparison {r v H U t s vp vm gp gm eu el : PTm n}
    (hu : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lowerVolume r v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le (r * t + v * H) (r * s + r * H + r * U + num 9 * v * U + eu + el) := by
  unfold upperVolume at hu
  unfold lowerVolume at hl
  ipra_le sl hu + sl hl

/-- Read the `10/11` rank fraction after clearing `2 * x₁^2 * b + 1`. -/
theorem original_rank_budget (r v x₁ b : PTm n)
    (hrv : Γ ⊢[PRAAx] le r v) (hx : Γ ⊢[PRAAx] le one x₁) (hb : Γ ⊢[PRAAx] le (num 5) b)
    (h : Γ ⊢[PRAAx] le ((two * (x₁ * x₁) * b) * v) ((two * (x₁ * x₁) * b + one) * r)) :
    Γ ⊢[PRAAx] le (num 10 * v) (num 11 * r) := by
  have hSq : Γ ⊢[PRAAx] le one (x₁ * x₁) := Common.one_le_mul _ _ hx hx
  have wide : Γ ⊢[PRAAx] le (num 10) (two * (x₁ * x₁) * b) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (mul_le_mul_left two hSq) hb)
  have split := eq_add_of_le hrv
  have h1 := mul_le_mul_right (monus v r) wide
  have hfit : Γ ⊢[PRAAx] le ((two * (x₁ * x₁) * b) * monus v r) r := by
    ipra_le sl h with natEq (congrMul (.eqRefl (two * (x₁ * x₁) * b)) split)
  ipra_le sl h1 + sl hfit with natEq (congrMul (.eqRefl (num 10)) split)

/-- Weaken `10 * v ≤ 11 * r` to `5 * v ≤ 6 * r`. -/
theorem rank_five_six_of_ten_eleven {r v : PTm n}
    (h : Γ ⊢[PRAAx] le (num 10 * v) (num 11 * r)) :
    Γ ⊢[PRAAx] le (num 5 * v) (num 6 * r) := by
  apply Common.mul_cancel_le (Common.one_le_two (Γ := Γ))
  ipra_le sl h + 𝔞 r

/-- The `10/11` rank bound and explicit rounding allowance pay the main inequality at constant `11`. -/
theorem main_signed_volume_inequality {r v H U t s vp vm gp gm eu el : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hcard : Γ ⊢[PRAAx] le (num 10 * v) (num 11 * r))
    (herror : Γ ⊢[PRAAx] le (num 10 * (eu + el)) (r * U))
    (hu : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lowerVolume r v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le t (s + num 11 * U) := by
  let A := r * H + r * U + num 9 * v * U + eu + el
  let B := v * H + num 11 * r * U
  have reserve : Γ ⊢[PRAAx] le A B := by
    have h01 := mul_le_mul_right (num 10 * H) hrv
    have h02 := mul_le_mul_right (num 9 * U) hcard
    have scaled : Γ ⊢[PRAAx] le (num 10 * A) (num 10 * B) := by
      ipra_le [A, B] sl h01 + sl h02 + sl herror
    exact Common.mul_cancel_le (Common.one_le_succ (num 9)) scaled
  have rows := retained_volume_comparison hu hl
  have sum : Γ ⊢[PRAAx] le (r * t + v * H) (r * (s + num 11 * U) + v * H) := by
    dsimp only [A, B] at reserve
    ipra_le sl rows + sl reserve
  exact Common.mul_cancel_le hr (le_of_add_le_add_right sum)

theorem main_signed_volume_from_original_rank
    {r v H U t s vp vm gp gm eu el x₁ b : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hx : Γ ⊢[PRAAx] le one x₁) (hb : Γ ⊢[PRAAx] le (num 5) b)
    (hcard : Γ ⊢[PRAAx] le ((two * (x₁ * x₁) * b) * v) ((two * (x₁ * x₁) * b + one) * r))
    (herror : Γ ⊢[PRAAx] le (num 10 * (eu + el)) (r * U))
    (hu : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lowerVolume r v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le t (s + num 11 * U) :=
  main_signed_volume_inequality hr hrv (original_rank_budget r v x₁ b hrv hx hb hcard) herror hu hl

-- ============================================================================
-- Section 2: Auxiliary-form completion budget and long-form height reduction
-- ============================================================================

def rankFactor (N level : PTm n) : PTm n := two * (N * N) * level

def completionCost (N level levelNumerator r v : PTm n) : PTm n :=
  (rankFactor N level + one) * monus v r * levelNumerator

/-- The cleared rank threshold pays the full auxiliary completion allowance. -/
theorem completion_budget (N level levelNumerator r v : PTm n)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level * v) ((rankFactor N level + one) * r)) :
    Γ ⊢[PRAAx] le (completionCost N level levelNumerator r v) (v * levelNumerator) := by
  let K := rankFactor N level
  let missing := monus v r
  have split : Γ ⊢[PRAAx] v ≐ r + missing := eq_add_of_le hrv
  have reduced : Γ ⊢[PRAAx] le (K * (r + missing)) ((K + one) * r) :=
    le_congr (congrMul (.eqRefl K) split) (.eqRefl _) rank
  have narrow : Γ ⊢[PRAAx] le (K * missing) r := by ipra_le sl reduced
  have full : Γ ⊢[PRAAx] le ((K + one) * missing) (r + missing) := by ipra_le sl narrow
  exact mul_le_mul_right levelNumerator (le_congr (.eqRefl _) split.eqSymm full)

def heightBudget (N level levelNumerator r v H loss vp vm gp gm idx err : PTm n) : Fm PTm n :=
  le (v * H + two * r * gp + vm)
    (vp + two * idx + completionCost N level levelNumerator r v +
      v * (levelNumerator + loss) + two * r * gm + err)

/-- Clear the long-form height inequality into `lowerVolume`. -/
theorem lower_volume_of_height_and_index (N level levelNumerator r v H loss vp vm gp gm idx err : PTm n)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level * v) ((rankFactor N level + one) * r))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator loss)
    (indexPay : Γ ⊢[PRAAx] le idx (num 3 * v * loss))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H loss vp vm gp gm idx err) :
    Γ ⊢[PRAAx] lowerVolume r v H loss vp vm gp gm err := by
  have complete := completion_budget N level levelNumerator r v hrv rank
  have scale := mul_le_mul_left v levelPay
  have index := mul_le_mul_left two indexPay
  unfold heightBudget at height
  ipra_le [lowerVolume] sl height + sl complete + 2 * sl scale + sl index

-- ============================================================================
-- Section 3: Class-one charge settlement and `32/33` / `5/6` rank bounds
-- ============================================================================

def classCharges (r v ℓ w A : PTm n) : PTm n := num 3 * r * ℓ + v * (ℓ + w) + A

/-- At `N ≥ 7` and `base ≥ 1`, `rankFactor N base ≥ 98 ≥ 32`, yielding both
`32 * v ≤ 33 * r` and `5 * v ≤ 6 * r`. -/
theorem rank_fraction_32_33 (N base r v : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 7) N) (hb : Γ ⊢[PRAAx] le one base)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N base * v) ((rankFactor N base + one) * r)) :
    Γ ⊢[PRAAx] le (num 32 * v) (num 33 * r) ⋏ le (num 5 * v) (num 6 * r) := by
  let K := rankFactor N base
  have hsq : Γ ⊢[PRAAx] le (num 49) (N * N) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hN hN)
  have wide : Γ ⊢[PRAAx] le (num 32) K := by
    have hK : Γ ⊢[PRAAx] le (num 98) K :=
      le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (mul_le_mul_left two hsq) hb)
    ipra_le sl hK + 66
  have split := eq_add_of_le hrv
  have fit : Γ ⊢[PRAAx] le (K * monus v r) r := by
    ipra_le sl rank with natEq (congrMul (.eqRefl K) split)
  have h32 : Γ ⊢[PRAAx] le (num 32 * v) (num 33 * r) := by
    have h1 := mul_le_mul_right (monus v r) wide
    ipra_le sl h1 + sl fit with natEq (congrMul (.eqRefl (num 32)) split)
  have h56 : Γ ⊢[PRAAx] le (num 5 * v) (num 6 * r) := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 31))
    ipra_le 5 * sl h32 + 27 * 𝔞 r
  exact .andI h32 h56

/-- Settle `classCharges` into a `3/2`-loss bound. -/
theorem settle_class_charges (r v ℓ w A T W : PTm n)
    (hr : Γ ⊢[PRAAx] le one r)
    (frac : Γ ⊢[PRAAx] le (num 32 * v) (num 33 * r))
    (cap : Γ ⊢[PRAAx] le A (v * ℓ))
    (budget : Γ ⊢[PRAAx] le (num 100 * ℓ) w)
    (price : Γ ⊢[PRAAx] le (num 3 * r * T) (num 3 * r * W + num 3 * classCharges r v ℓ w A + r * w)) :
    Γ ⊢[PRAAx] le (two * T) (two * W + num 3 * w) := by
  have small : Γ ⊢[PRAAx] le (two * (num 3 * classCharges r v ℓ w A + r * w)) (num 9 * r * w) := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 31))
    unfold classCharges
    ipra_le 192 * sl cap + 12 * 𝔞 ℓ * sl frac + 6 * 𝔞 w * sl frac + 10 * 𝔞 r * sl budget +
      28 * 𝔞 (r * ℓ) + 16 * 𝔞 (r * w)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ two) hr)
  ipra_le 2 * sl price + sl small

/-- Weaken `2 * T ≤ 2 * W + 3 * w` to `T ≤ W + 10 * w`. -/
theorem ten_loss_of_three_halves (T W w : PTm n)
    (h : Γ ⊢[PRAAx] le (two * T) (two * W + num 3 * w)) :
    Γ ⊢[PRAAx] le T (W + num 10 * w) := by
  apply Common.mul_cancel_le (Common.one_le_two (Γ := Γ))
  ipra_le sl h + 17 * 𝔞 w

#print axioms retained_volume_comparison
#print axioms original_rank_budget
#print axioms rank_five_six_of_ten_eleven
#print axioms main_signed_volume_inequality
#print axioms main_signed_volume_from_original_rank
#print axioms completion_budget
#print axioms lower_volume_of_height_and_index
#print axioms rank_fraction_32_33
#print axioms settle_class_charges
#print axioms ten_loss_of_three_halves

end LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets
