import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricDecayPower
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinomialCubicLower
import IPRADerivations.Combinatorics.WeightedTests.SpreadSelectionCount
import IPRADerivations.Foundations.PowerTactics

/-!
# General Geometric-Decay Power Bounds from Nonnegative Arithmetic Logarithm Budgets

General nonnegative arithmetic inequalities (moved out of `GRH/Completion/`):

1. **Scaled `8/3` decay budget (`logEnough`)**:
   - `logEnough E logB logDen`:
     `(8 (E + 1)) ^ (5 · logDen) · 3 ^ (6 · logB) ≤ 8 ^ (6 · logB) · 3 ^ (5 · logDen)`,
     expressing `((8/3) (E + 1)) ^ 5 ≤ (8/3) ^ (6 L)` where `L = logB / logDen`.
   - `rate_of_le`: `dimR ≤ dim` implies `2 · dimR ≤ 5 · dim`.
   - `transfer`: if `A + C = B + D` and `X · (8/3) ^ C ≤ (8/3) ^ B`, then `X ≤ (8/3) ^ A`.
   - `decay_enough_of_count`: `decayEnough E dim dimR K` whenever `1 ≤ dim`, `1 ≤ logDen`,
     `2 · dimR ≤ 5 · dim`, `3 · dim · logB ≤ K · dimR · logDen + dimR · logDen`, and `logEnough`.
   - `decay_enough_at_step_count`: `decayEnough E dim dimR (stepCount dim dimR logB logDen)` under
     `1 ≤ dim`, `1 ≤ dimR`, `1 ≤ logDen`, `2 · dimR ≤ 5 · dim`, and `logEnough`.

2. **Base-`3` exponential lower bound bridge (`baseThreeLower`, `levelEnough`)**:
   - `baseThreeLower u v logB logDen`: `u ^ logDen ≤ 3 ^ logB · v ^ logDen` (`u / v ≤ 3 ^ L`).
   - `levelEnough E u v`: `(8 (E + 1)) ^ 20 · v ^ 21 ≤ 3 ^ 20 · u ^ 21`.
   - `three_fifteen`: `3 ^ 15 ≤ 8 ^ 8`.
   - `log_enough_of_base_three`: combines `1 ≤ v`, `baseThreeLower`, and `levelEnough` to prove
     `logEnough E logB logDen`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GeometricDecayLogBudget

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogCore
  (decay_of_scaled_power one_le_eight one_le_three three_le_eight)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBinomial (le_of_pw_le_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionCount (decayEnough stepCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The logarithm inequality.**
`(8 (E + 1)) ^ (5 · logDen) · 3 ^ (6 · logB) ≤ 8 ^ (6 · logB) · 3 ^ (5 · logDen)`: with
`L = logB / logDen`, `((8/3) (E + 1)) ^ 5 ≤ (8/3) ^ (6 L)`. -/
def logEnough (E logB logDen : PTm n) : Fm PTm n :=
  le (pw (num 8 * (E + one)) (num 5 * logDen) * pw (num 3) (num 6 * logB))
    (pw (num 8) (num 6 * logB) * pw (num 3) (num 5 * logDen))

/-- The rate guard from `dimR ≤ dim`. -/
theorem rate_of_le (dim dimR : PTm n) (h : Γ ⊢[PRAAx] le dimR dim) :
    Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim) := by
  ipra_le!

/-- Moving exponents: if `A + C = B + D` and `X · (8/3) ^ C ≤ (8/3) ^ B`, then
`X ≤ (8/3) ^ A`. -/
theorem transfer (X A B C D : PTm n)
    (e : Γ ⊢[PRAAx] A + C ≐ B + D)
    (h : Γ ⊢[PRAAx] le (pw (num 8) C * X * pw (num 3) B) (pw (num 8) B * pw (num 3) C)) :
    Γ ⊢[PRAAx] le (X * pw (num 3) A) (pw (num 8) A) := by
  have eq3 : Γ ⊢[PRAAx] pw (num 3) A * pw (num 3) C ≐ pw (num 3) B * pw (num 3) D := by
    ipra_pow_eq with [e]
  have eq8 : Γ ⊢[PRAAx] pw (num 8) A * pw (num 8) C ≐ pw (num 8) B * pw (num 8) D := by
    ipra_pow_eq with [e]
  have hd : Γ ⊢[PRAAx] le (pw (num 3) D) (pw (num 8) D) := by ipra_pow_le
  ipra_cancel (pw (num 8) C * pw (num 3) B)
  ipra_le 𝔞 (pw (num 3) B) * 𝔞 (pw (num 8) B) * sl hd + 𝔞 (pw (num 3) A) * sl h with
    𝔞 (pw (num 3) B) * natEq eq8 - 𝔞 (pw (num 8) B) * natEq eq3

/-- **The power inequality from the logarithm inequality, for a number of steps above the count.**
`K` is any number of steps with `3 · dim · logB ≤ (K + 1) · dimR · logDen`. -/
theorem decay_enough_of_count (E dim dimR logB logDen K : PTm n)
    (hdim : Γ ⊢[PRAAx] le one dim) (hD : Γ ⊢[PRAAx] le one logDen)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim))
    (lower : Γ ⊢[PRAAx] le (num 3 * dim * logB) (K * dimR * logDen + dimR * logDen))
    (log : Γ ⊢[PRAAx] logEnough E logB logDen) :
    Γ ⊢[PRAAx] decayEnough E dim dimR K := by
  have hq : Γ ⊢[PRAAx] le one (num 5 * dim) := by ipra_le!
  have atDim : Γ ⊢[PRAAx] le
      (pw (num 8) (num 5 * logDen * dim) * pw (E + one) (num 5 * dim * logDen) *
        pw (num 3) (num 6 * logB * dim))
      (pw (num 8) (num 6 * logB * dim) * pw (num 3) (num 5 * logDen * dim)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw dim log)
  have fits : Γ ⊢[PRAAx] le (num 6 * logB * dim)
      (two * dimR * (K * logDen) + num 5 * logDen * dim) := by
    ipra_le 2 * sl lower + 𝔞 logDen * sl rate
  have core : Γ ⊢[PRAAx] le
      (pw (E + one) (num 5 * dim * logDen) * pw (num 3) (two * dimR * (K * logDen)))
      (pw (num 8) (two * dimR * (K * logDen))) :=
    transfer (pw (E + one) (num 5 * dim * logDen)) (two * dimR * (K * logDen))
      (num 6 * logB * dim) (num 5 * logDen * dim)
      (monus (two * dimR * (K * logDen) + num 5 * logDen * dim) (num 6 * logB * dim))
      (eq_add_of_le fits) atDim
  exact decay_of_scaled_power (num 5 * dim) (two * dimR) K (E + one) logDen hq hD core

/-- **The power inequality at the number of translates allowed by the count.** -/
theorem decay_enough_at_step_count (E dim dimR logB logDen : PTm n)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim))
    (log : Γ ⊢[PRAAx] logEnough E logB logDen) :
    Γ ⊢[PRAAx] decayEnough E dim dimR (stepCount dim dimR logB logDen) := by
  have above : Γ ⊢[PRAAx] lt (num 3 * dim * logB)
      ((dimR * logDen) * succ (quo (num 3 * dim * logB) (dimR * logDen))) :=
    Division.lt_mul_succ_quo (Common.pos_of_one_le (by ipra_pos : Γ ⊢[PRAAx] le one (dimR * logDen)))
  have lower : Γ ⊢[PRAAx] le (num 3 * dim * logB)
      (stepCount dim dimR logB logDen * dimR * logDen + dimR * logDen) := by
    unfold stepCount; ipra_le! with [above]
  exact decay_enough_of_count E dim dimR logB logDen (stepCount dim dimR logB logDen)
    hdim hD rate lower log

/-- Lower bound of the exponential of `L = logB / logDen` in the base `3`:
`u ^ logDen ≤ 3 ^ logB · v ^ logDen`, that is `u / v ≤ 3 ^ L`. -/
def baseThreeLower (u v logB logDen : PTm n) : Fm PTm n :=
  le (pw u logDen) (pw (num 3) logB * pw v logDen)

/-- The level inequality in terms of the ratio `u / v`:
`(8 (E + 1)) ^ 20 · v ^ 21 ≤ 3 ^ 20 · u ^ 21`, that is `((8/3) (E + 1)) ^ 20 ≤ (u / v) ^ 21`. -/
def levelEnough (E u v : PTm n) : Fm PTm n :=
  le (pw (num 8 * (E + one)) (num 20) * pw v (num 21)) (pw (num 3) (num 20) * pw u (num 21))

/-- `3 ^ 15 ≤ 8 ^ 8` (`(8/3) ^ 8 ≥ 3 ^ 7`, so `(8/3) ^ 24 ≥ 3 ^ 21`). -/
theorem three_fifteen : Γ ⊢[PRAAx] le (pw (num 3 : PTm n) (num 15)) (pw (num 8) (num 8)) := by
  ipra_pow_le

/-- **The logarithm inequality from a lower bound of the logarithm in the base `3` and a power
inequality between `E` and `u / v`.** -/
theorem log_enough_of_base_three (E u v logB logDen : PTm n)
    (hv : Γ ⊢[PRAAx] le one v)
    (lowerLog : Γ ⊢[PRAAx] baseThreeLower u v logB logDen)
    (level : Γ ⊢[PRAAx] levelEnough E u v) :
    Γ ⊢[PRAAx] logEnough E logB logDen := by
  have h1 : Γ ⊢[PRAAx] le (pw (num 8 * (E + one)) (num 20 * logDen) * pw v (num 21 * logDen))
      (pw (num 3) (num 20 * logDen) * pw u (num 21 * logDen)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw logDen level)
  have h2 : Γ ⊢[PRAAx] le (pw u (num 21 * logDen))
      (pw (num 3) (logB * num 21) * pw v (num 21 * logDen)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (num 21) lowerLog)
  have hA : Γ ⊢[PRAAx] le (pw (num 8 * (E + one)) (num 20 * logDen))
      (pw (num 3) (num 20 * logDen) * pw (num 3) (logB * num 21)) := by
    ipra_cancel (pw v (num 21 * logDen))
  have hB : Γ ⊢[PRAAx] le (pw (num 3) (logB * num 21) * pw (num 3) (num 24 * logB))
      (pw (num 8) (num 24 * logB)) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (num 3 * logB) three_fifteen)
  have hC : Γ ⊢[PRAAx] le
      (pw (num 8 * (E + one)) (num 20 * logDen) * pw (num 3) (num 24 * logB))
      (pw (num 8) (num 24 * logB) * pw (num 3) (num 20 * logDen)) := by
    ipra_le 𝔞 (pw (num 3) (num 24 * logB)) * sl hA + 𝔞 (pw (num 3) (num 20 * logDen)) * sl hB
  unfold logEnough
  ipra_pow_lift at (num 4) with []
  have tl : Γ ⊢[PRAAx] pw (pw (num 8 * (E + one)) (num 5 * logDen) * pw (num 3) (num 6 * logB)) (num 4) ≐
      pw (num 8 * (E + one)) (num 20 * logDen) * pw (num 3) (num 24 * logB) := by ipra_pow_eq
  have tr : Γ ⊢[PRAAx] pw (pw (num 8) (num 6 * logB) * pw (num 3) (num 5 * logDen)) (num 4) ≐
      pw (num 8) (num 24 * logB) * pw (num 3) (num 20 * logDen) := by ipra_pow_eq
  exact le_congr tl.eqSymm tr.eqSymm hC

#print axioms rate_of_le
#print axioms transfer
#print axioms decay_enough_of_count
#print axioms decay_enough_at_step_count
#print axioms three_fifteen
#print axioms log_enough_of_base_three

end LeanProofs.IPRA.Analysis.GeometricDecayLogBudget
