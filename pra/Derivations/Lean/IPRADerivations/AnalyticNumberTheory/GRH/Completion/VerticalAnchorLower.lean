import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAnchorStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorScalarLower

/-!
# The anchor value of the schedule off the real axis has an explicit lower bound

The anchor family of the continuation has the constants
`lam(t, p, x) = lam0(x)·st(x)^t`, `lam = AnchorMixedScalars.scheduleScalar κ lam0 Rk pk`,
`st(x) = stepConstant κ(x) (anchorDegree Rk(x) pk(x))` (the truncated exponential `E_K(κ(x)/2)`).
Off the real axis there is no sign; `VerticalBoundAbstract.window_two_sided` divides by the anchor
value and asks only for

  `lamLower : lower lam ll ld`,   `1 ≤ ll`,   `1 ≤ ld`.

Here these are derived for a purely imaginary rate `κ(x)` (the path leaves the real axis
vertically) from `VerticalAnchorStep` (`|st| ≥ (2^q − 1)/2^q`) and `GaussianRationalLowerOrder`
(powers and multiples), with `R = Rk(x)`, `q = pk(x)`.

## The constants

For a stage `t` and a starting bound `|lam0(x)| ≥ l0n/l0d`:

  `AnchorScalarLower.lowerNum pk l0n t x = l0n·(2^q − 1)^t`,
  `verticalDen pk l0d t x = l0d·(2^q)^t`,
  `thirdDen l0d = 3·l0d`,   `sixthDen l0d = 6·l0d`,   `halfDen l0d = 2·l0d`
  (with the numerator `l0n`).

## Results

* `schedule_scalar_lower`: **`|lam(t, p, x)| ≥ l0n·(2^q − 1)^t / (l0d·(2^q)^t)`**, for every stage
  `t` and demand `p`;
* `schedule_scalar_third`: **`|lam(t, p, x)| ≥ l0n/(3·l0d)`** for `t + 1 ≤ 2^q`, `1 ≤ q`;
* `schedule_scalar_sixth`: `|lam(t, p, x)| ≥ l0n/(6·l0d)` for `t ≤ 2^q`, `1 ≤ q` (the range of
  `VerticalDominationCentre.centre_domination_three`);
* `schedule_scalar_half`: `|lam(t, p, x)| ≥ l0n/(2·l0d)` for `2·t ≤ 2^q`;
* `vertical_den_positive`, `third_den_positive`, `sixth_den_positive`, `half_den_positive`: the
  side condition `1 ≤ ld` for these constants from `1 ≤ l0d`; the side condition `1 ≤ ll` is
  `AnchorScalarLower.lower_num_positive` (from `1 ≤ l0n`, `1 ≤ q`) for the first statement and the
  hypothesis `1 ≤ l0n` itself for the others;
* `last_anchor_lower`, `last_anchor_third`, `last_anchor_sixth`, `last_anchor_half`: the
  hypothesis `lamLower` of
  `VerticalBoundAbstract.window_two_sided` for `lam = scheduleScalar κ lam0 Rk pk` at
  `(scalarAt T x, scalarAt P x, x)`.

No positivity is asserted: off the axis the anchor value is a complex number.

Not proved here (named hypotheses):
* `himag`: the rate `κ(x)` is purely imaginary (`GaussianExponentialImaginaryAxis.imaginary`);
* `hR`, `hκ`: `1 ≤ Rk(x)`, `|κ(x)| ≤ Rk(x)`;
* `lam0Lower`, `hl0d`: `|lam0(x)| ≥ l0n/l0d`, `1 ≤ l0d`. No relation between `lam0` and the value
  of the anchor factor at the first centre of the vertical path is proved or assumed;
* `hp`, `ht`: `1 ≤ pk(x)` and the range of the stage, where stated.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAnchorLower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_mono scaled_power_lower scaled_power_denominator)
open SignedGammaWindowSelection.Grid (scalarAt)
open AnchorMixedScalars (scheduleScalar schedule_scalar_at)
open AnchorScalarLower (lowerNum)
open VerticalAnchorStep (step_constant_lower power_three power_six power_two power_den_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants -/

/-- The denominator `l0d·(2^q)^t` of the lower bound of the anchor value, `q = pk(x)`. -/
abbrev verticalDen (pk : PTm 1) (l0d t x : PTm n) : PTm n :=
  l0d*pw (pw two (inst1 pk x)) t

/-- The denominator `3·l0d` of the lower bound on `t + 1 ≤ 2^q`. -/
abbrev thirdDen (l0d : PTm n) : PTm n := num 3*l0d

/-- The denominator `6·l0d` of the lower bound on `t ≤ 2^q`. -/
abbrev sixthDen (l0d : PTm n) : PTm n := num 6*l0d

/-- The denominator `2·l0d` of the lower bound on `2·t ≤ 2^q`. -/
abbrev halfDen (l0d : PTm n) : PTm n := two*l0d

/-- `1 ≤ l0d·(2^q)^t` for `1 ≤ l0d`. -/
theorem vertical_den_positive (pk : PTm 1) (l0d t x : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d) :
    Γ ⊢[PRAAx] le one (verticalDen pk l0d t x) :=
  scaled_power_denominator l0d _ t hl0d (pw_one_le Common.one_le_two _)

/-- `1 ≤ 3·l0d` for `1 ≤ l0d`. -/
theorem third_den_positive (l0d : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d) :
    Γ ⊢[PRAAx] le one (thirdDen l0d) :=
  positive_product _ _ (by ipra_pos) hl0d

/-- `1 ≤ 6·l0d` for `1 ≤ l0d`. -/
theorem sixth_den_positive (l0d : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d) :
    Γ ⊢[PRAAx] le one (sixthDen l0d) :=
  positive_product _ _ (by ipra_pos) hl0d

/-- `1 ≤ 2·l0d` for `1 ≤ l0d`. -/
theorem half_den_positive (l0d : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d) :
    Γ ⊢[PRAAx] le one (halfDen l0d) :=
  positive_product _ _ Common.one_le_two hl0d

/-! ### The anchor value of a stage -/

/-- **`|lam0(x)·st(x)^t| ≥ l0n·(2^q − 1)^t / (l0d·(2^q)^t)`**, `q = pk(x)`, for a purely imaginary
rate `κ(x)` with `|κ(x)| ≤ Rk(x)`. -/
theorem schedule_scalar_lower (κ lam0 Rk pk : PTm 1) (t p x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) t p x)
      (lowerNum pk l0n t x) (verticalDen pk l0d t x) := by
  rw [schedule_scalar_at]
  exact scaled_power_lower _ _ l0n l0d _ _ t hl0d (pw_one_le Common.one_le_two _) lam0Lower
    (step_constant_lower (inst1 κ x) (inst1 Rk x) (inst1 pk x) hR hκ himag)

/-- **`|lam0(x)·st(x)^t| ≥ l0n/(3·l0d)`** for `t + 1 ≤ 2^q`, `1 ≤ q`, `q = pk(x)`. -/
theorem schedule_scalar_third (κ lam0 Rk pk : PTm 1) (t p x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (hp : Γ ⊢[PRAAx] le one (inst1 pk x)) (ht : Γ ⊢[PRAAx] le (t+one) (pw two (inst1 pk x)))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) t p x) l0n (thirdDen l0d) :=
  lower_mono _ _ _ _ _ (vertical_den_positive pk l0d t x hl0d) (third_den_positive l0d hl0d)
    (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (l0n*l0d) (power_three (inst1 pk x) t hp ht)))
    (schedule_scalar_lower κ lam0 Rk pk t p x l0n l0d himag hR hκ hl0d lam0Lower)

/-- `|lam0(x)·st(x)^t| ≥ l0n/(6·l0d)` for `t ≤ 2^q`, `1 ≤ q`, `q = pk(x)`. -/
theorem schedule_scalar_sixth (κ lam0 Rk pk : PTm 1) (t p x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (hp : Γ ⊢[PRAAx] le one (inst1 pk x)) (ht : Γ ⊢[PRAAx] le t (pw two (inst1 pk x)))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) t p x) l0n (sixthDen l0d) :=
  lower_mono _ _ _ _ _ (vertical_den_positive pk l0d t x hl0d) (sixth_den_positive l0d hl0d)
    (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (l0n*l0d) (power_six (inst1 pk x) t hp ht)))
    (schedule_scalar_lower κ lam0 Rk pk t p x l0n l0d himag hR hκ hl0d lam0Lower)

/-- `|lam0(x)·st(x)^t| ≥ l0n/(2·l0d)` for `2·t ≤ 2^q`, `q = pk(x)`. -/
theorem schedule_scalar_half (κ lam0 Rk pk : PTm 1) (t p x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (ht : Γ ⊢[PRAAx] le (two*t) (pw two (inst1 pk x)))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) t p x) l0n (halfDen l0d) :=
  lower_mono _ _ _ _ _ (vertical_den_positive pk l0d t x hl0d) (half_den_positive l0d hl0d)
    (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (l0n*l0d) (power_two (inst1 pk x) t ht)))
    (schedule_scalar_lower κ lam0 Rk pk t p x l0n l0d himag hR hκ hl0d lam0Lower)

/-! ### The anchor value of the last stage, in the format of the two-sided bound -/

/-- **`lamLower` of `VerticalBoundAbstract.window_two_sided`** for the anchor family of the
schedule, with `ll = l0n·(2^q − 1)^T'`, `ld = l0d·(2^q)^T'`, `T' = scalarAt T x`. -/
theorem last_anchor_lower (κ lam0 Rk pk T P : PTm 1) (x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x)
      (lowerNum pk l0n (scalarAt T x) x) (verticalDen pk l0d (scalarAt T x) x) :=
  schedule_scalar_lower κ lam0 Rk pk _ _ x l0n l0d himag hR hκ hl0d lam0Lower

/-- `lamLower` with the constants `ll = l0n`, `ld = 3·l0d`, for `T' + 1 ≤ 2^q`, `1 ≤ q`. -/
theorem last_anchor_third (κ lam0 Rk pk T P : PTm 1) (x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (ht : Γ ⊢[PRAAx] le (scalarAt T x+one) (pw two (inst1 pk x)))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x)
      l0n (thirdDen l0d) :=
  schedule_scalar_third κ lam0 Rk pk _ _ x l0n l0d himag hR hκ hp ht hl0d lam0Lower

/-- `lamLower` with the constants `ll = l0n`, `ld = 6·l0d`, for `T' ≤ 2^q`, `1 ≤ q`. -/
theorem last_anchor_sixth (κ lam0 Rk pk T P : PTm 1) (x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (ht : Γ ⊢[PRAAx] le (scalarAt T x) (pw two (inst1 pk x)))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x)
      l0n (sixthDen l0d) :=
  schedule_scalar_sixth κ lam0 Rk pk _ _ x l0n l0d himag hR hκ hp ht hl0d lam0Lower

/-- `lamLower` with the constants `ll = l0n`, `ld = 2·l0d`, for `2·T' ≤ 2^q`. -/
theorem last_anchor_half (κ lam0 Rk pk T P : PTm 1) (x l0n l0d : PTm n)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 κ x))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) (inst1 Rk x) one)
    (ht : Γ ⊢[PRAAx] le (two*scalarAt T x) (pw two (inst1 pk x)))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x)
      l0n (halfDen l0d) :=
  schedule_scalar_half κ lam0 Rk pk _ _ x l0n l0d himag hR hκ ht hl0d lam0Lower

#print axioms vertical_den_positive
#print axioms schedule_scalar_lower
#print axioms schedule_scalar_third
#print axioms schedule_scalar_sixth
#print axioms schedule_scalar_half
#print axioms last_anchor_lower
#print axioms last_anchor_third
#print axioms last_anchor_sixth
#print axioms last_anchor_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAnchorLower
