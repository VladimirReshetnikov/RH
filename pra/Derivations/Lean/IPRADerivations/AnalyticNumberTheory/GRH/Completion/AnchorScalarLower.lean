import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorScalarStep
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaWindowSelection

/-!
# The anchor value of the schedule is a positive real with an explicit lower bound

The anchor family of the continuation has the constants
`lam(t, p, x) = lam0(x)·st(x)^t`, `lam = AnchorMixedScalars.scheduleScalar κ lam0 Rk pk`,
`st(x) = stepConstant κ(x) (anchorDegree Rk(x) pk(x))` (the truncated exponential `E_K(κ(x)/2)`).
The positivity argument (`PositivityBoundAbstract.positivity_upper`,
`PositivityBoundHeaded.headed_centre_upper`) divides by the anchor value of the last stage and
asks for

  `lamPos   : positive (inst3 lam (scalarAt T x) (scalarAt P x) x)`,
  `lamLower : lower (inst3 lam (scalarAt T x) (scalarAt P x) x) ll ld`,   `1 ≤ ll`,   `1 ≤ ld`.

Here these are derived for a negative rational rate `κ(x)/2 = −A/B` from
`AnchorScalarStep` (the step constant is a nonnegative real, `≥ (2^q − 1)/(2^q·3^R)`) and
`GaussianRationalLowerOrder` (powers and multiples), with `R = Rk(x)`, `q = pk(x)`.

## The constants

For a stage `t` and a starting bound `|lam0(x)| ≥ l0n/l0d`:

  `lowerNum pk l0n t x = l0n·(2^q − 1)^t`,   `lowerDen Rk pk l0d t x = l0d·(2^q·3^R)^t`,
  `halfDen Rk l0d t x = l0d·(2·3^R)^t`      (with the numerator `l0n`).

## Results

* `schedule_scalar_positive`: `lam(t, p, x)` is a nonnegative real, for every stage `t` and
  demand `p`;
* `schedule_scalar_lower`: **`|lam(t, p, x)| ≥ l0n·(2^q − 1)^t / (l0d·(2^q·3^R)^t)`**;
* `schedule_scalar_lower_half`: `|lam(t, p, x)| ≥ l0n / (l0d·(2·3^R)^t)`;
* `lower_num_positive`, `lower_den_positive`, `half_den_positive`: the side conditions `1 ≤ ll`,
  `1 ≤ ld` for these constants, from `1 ≤ l0n`, `1 ≤ l0d` (and `1 ≤ q` for the numerator);
* `last_anchor_positive`, `last_anchor_lower`, `last_anchor_lower_half`: the hypotheses `lamPos`
  and `lamLower` of `PositivityBoundHeaded.headed_centre_upper` for
  `lam = scheduleScalar κ lam0 Rk pk`, at `(scalarAt T x, scalarAt P x, x)`.

Not proved here (named hypotheses):
* `hneg`: the rate `κ(x)/2` is the code of the negative rational `−A/B`
  (`qmul (inst1 κ x) half ≐ qnegative (radiusPoint A B)`);
* `hR`, `hB`, `hAR`, `hp`: `1 ≤ Rk(x)`, `1 ≤ B`, `A ≤ Rk(x)·B`, `1 ≤ pk(x)`;
* `lam0Pos`, `lam0Lower`, `hl0n`, `hl0d`: the starting constant `lam0(x)` is a nonnegative real with
  `|lam0(x)| ≥ l0n/l0d`, `1 ≤ l0n`, `1 ≤ l0d`. No relation between `lam0` and the value of the
  anchor factor at the first centre is proved or assumed.

The lower bound decays geometrically in the stage: at the last stage `T' = scalarAt T x` it is
`(l0n/l0d)·((2^q − 1)/(2^q·3^R))^T'`. The true value of the step constant is `exp(−A/B) ≥ exp(−R)`;
the base `3^R` comes from the cap `AnchorGermTable.exponential_cap` of `E_K(A/B)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorScalarLower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (qnegative)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianPositiveRealArithmetic (positive)
open SignedGammaWindowSelection.Grid (scalarAt)
open AnchorMixedScalars (scheduleScalar schedule_scalar_at)
open AnchorScalarStep (step_constant_positive step_constant_lower step_constant_lower_half
  two_le_power)
open GaussianRationalLowerOrder (scaled_power_positive scaled_power_lower scaled_power_numerator
  scaled_power_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants -/

/-- The numerator `l0n·(2^q − 1)^t` of the lower bound of the anchor value, `q = pk(x)`. -/
abbrev lowerNum (pk : PTm 1) (l0n t x : PTm n) : PTm n :=
  l0n*pw (monus (pw two (inst1 pk x)) one) t

/-- The denominator `l0d·(2^q·3^R)^t` of the lower bound of the anchor value, `R = Rk(x)`,
`q = pk(x)`. -/
abbrev lowerDen (Rk pk : PTm 1) (l0d t x : PTm n) : PTm n :=
  l0d*pw (pw two (inst1 pk x)*pw (num 3) (inst1 Rk x)) t

/-- The denominator `l0d·(2·3^R)^t` of the simplified lower bound, `R = Rk(x)`. -/
abbrev halfDen (Rk : PTm 1) (l0d t x : PTm n) : PTm n :=
  l0d*pw (two*pw (num 3) (inst1 Rk x)) t

theorem step_num_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (monus (pw two q) one) := by
  have h2 := two_le_power q hq
  have e := eq_add_of_le (pw_one_le (Γ := Γ) Common.one_le_two q)
  ipra_le! with [h2, e]

theorem step_den_positive (R q : PTm n) : Γ ⊢[PRAAx] le one (pw two q*pw (num 3) R) :=
  positive_product _ _ (pw_one_le Common.one_le_two q) (pw_one_le (by ipra_pos) R)

theorem step_half_positive (R : PTm n) : Γ ⊢[PRAAx] le one (two*pw (num 3) R) :=
  positive_product _ _ Common.one_le_two (pw_one_le (by ipra_pos) R)

/-- `1 ≤ l0n·(2^q − 1)^t` for `1 ≤ l0n`, `1 ≤ q`. -/
theorem lower_num_positive (pk : PTm 1) (l0n t x : PTm n) (hl0n : Γ ⊢[PRAAx] le one l0n)
    (hp : Γ ⊢[PRAAx] le one (inst1 pk x)) : Γ ⊢[PRAAx] le one (lowerNum pk l0n t x) :=
  scaled_power_numerator l0n _ t hl0n (step_num_positive _ hp)

/-- `1 ≤ l0d·(2^q·3^R)^t` for `1 ≤ l0d`. -/
theorem lower_den_positive (Rk pk : PTm 1) (l0d t x : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d) :
    Γ ⊢[PRAAx] le one (lowerDen Rk pk l0d t x) :=
  scaled_power_denominator l0d _ t hl0d (step_den_positive _ _)

/-- `1 ≤ l0d·(2·3^R)^t` for `1 ≤ l0d`. -/
theorem half_den_positive (Rk : PTm 1) (l0d t x : PTm n) (hl0d : Γ ⊢[PRAAx] le one l0d) :
    Γ ⊢[PRAAx] le one (halfDen Rk l0d t x) :=
  scaled_power_denominator l0d _ t hl0d (step_half_positive _)

/-! ### The anchor value of a stage -/

/-- **The anchor value `lam0(x)·st(x)^t` is a nonnegative real**, for every stage `t` and demand
`p`, when the rate is a negative rational `κ(x)/2 = −A/B`. -/
theorem schedule_scalar_positive (κ lam0 Rk pk : PTm 1) (t p x A B : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (inst1 Rk x*B)) (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (lam0Pos : Γ ⊢[PRAAx] positive (inst1 lam0 x)) :
    Γ ⊢[PRAAx] positive (inst3 (scheduleScalar κ lam0 Rk pk) t p x) := by
  rw [schedule_scalar_at]
  exact scaled_power_positive _ _ t lam0Pos
    (step_constant_positive (inst1 κ x) A B (inst1 Rk x) (inst1 pk x) hneg hR hB hAR hp)

/-- **`|lam0(x)·st(x)^t| ≥ l0n·(2^q − 1)^t / (l0d·(2^q·3^R)^t)`**, `R = Rk(x)`, `q = pk(x)`. -/
theorem schedule_scalar_lower (κ lam0 Rk pk : PTm 1) (t p x A B l0n l0d : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (inst1 Rk x*B)) (hl0d : Γ ⊢[PRAAx] le one l0d)
    (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) t p x)
      (lowerNum pk l0n t x) (lowerDen Rk pk l0d t x) := by
  rw [schedule_scalar_at]
  exact scaled_power_lower _ _ l0n l0d _ _ t hl0d (step_den_positive _ _) lam0Lower
    (step_constant_lower (inst1 κ x) A B (inst1 Rk x) (inst1 pk x) hneg hR hB hAR)

/-- `|lam0(x)·st(x)^t| ≥ l0n / (l0d·(2·3^R)^t)`, `R = Rk(x)`, for `1 ≤ pk(x)`. -/
theorem schedule_scalar_lower_half (κ lam0 Rk pk : PTm 1) (t p x A B l0n l0d : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (inst1 Rk x*B)) (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) t p x) l0n (halfDen Rk l0d t x) := by
  rw [schedule_scalar_at]
  exact lower_congr (.eqRefl _)
    ((congrMul (.eqRefl l0n) (pw_base_one t)).eqTrans (Common.mul_one_right l0n)) (.eqRefl _)
    (scaled_power_lower _ _ l0n l0d one _ t hl0d (step_half_positive _) lam0Lower
      (step_constant_lower_half (inst1 κ x) A B (inst1 Rk x) (inst1 pk x) hneg hR hB hAR hp))

/-! ### The anchor value of the last stage, in the format of the positivity bound -/

/-- **`lamPos` of `PositivityBoundHeaded.headed_centre_upper`** for the anchor family of the
schedule. -/
theorem last_anchor_positive (κ lam0 Rk pk T P : PTm 1) (x A B : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (inst1 Rk x*B)) (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (lam0Pos : Γ ⊢[PRAAx] positive (inst1 lam0 x)) :
    Γ ⊢[PRAAx] positive (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x) :=
  schedule_scalar_positive κ lam0 Rk pk _ _ x A B hneg hR hB hAR hp lam0Pos

/-- **`lamLower` of `PositivityBoundHeaded.headed_centre_upper`** for the anchor family of the
schedule, with `ll = l0n·(2^q − 1)^T'`, `ld = l0d·(2^q·3^R)^T'`, `T' = scalarAt T x`. -/
theorem last_anchor_lower (κ lam0 Rk pk T P : PTm 1) (x A B l0n l0d : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (inst1 Rk x*B)) (hl0d : Γ ⊢[PRAAx] le one l0d)
    (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x)
      (lowerNum pk l0n (scalarAt T x) x) (lowerDen Rk pk l0d (scalarAt T x) x) :=
  schedule_scalar_lower κ lam0 Rk pk _ _ x A B l0n l0d hneg hR hB hAR hl0d lam0Lower

/-- `lamLower` with the simplified constants `ll = l0n`, `ld = l0d·(2·3^R)^T'`. -/
theorem last_anchor_lower_half (κ lam0 Rk pk T P : PTm 1) (x A B l0n l0d : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (inst1 Rk x*B)) (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (hl0d : Γ ⊢[PRAAx] le one l0d) (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d) :
    Γ ⊢[PRAAx] lower (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x)
      l0n (halfDen Rk l0d (scalarAt T x) x) :=
  schedule_scalar_lower_half κ lam0 Rk pk _ _ x A B l0n l0d hneg hR hB hAR hp hl0d lam0Lower

#print axioms lower_num_positive
#print axioms lower_den_positive
#print axioms half_den_positive
#print axioms schedule_scalar_positive
#print axioms schedule_scalar_lower
#print axioms schedule_scalar_lower_half
#print axioms last_anchor_positive
#print axioms last_anchor_lower
#print axioms last_anchor_lower_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorScalarLower
