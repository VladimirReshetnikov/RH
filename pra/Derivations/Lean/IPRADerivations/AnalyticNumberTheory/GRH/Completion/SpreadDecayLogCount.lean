import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogCore
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionFamily

/-!
# The power inequality of the greedy selection from a logarithm inequality

`SpreadSelectionCount.decayEnough E dim dimR K` is `(E + 1) · (5 dim ∸ 2 dimR) ^ K ≤ (5 dim) ^ K`.
The selection needs it at `K = stepCount dim dimR logB logDen = ⌊3 · dim · logB / (dimR · logDen)⌋`,
where `logB / logDen` is the arithmetic logarithm `L` of the weight base. This module derives it
from one inequality between `E` and the logarithm:

* `logEnough E logB logDen`:
  `(8 (E + 1)) ^ (5 · logDen) · 3 ^ (6 · logB) ≤ 8 ^ (6 · logB) · 3 ^ (5 · logDen)`,
  that is `((8/3) (E + 1)) ^ 5 ≤ (8/3) ^ (6 L)`, or `log (E + 1) ≤ log (8/3) · ((6/5) L - 1)`.
* `decay_enough_of_count`: `decayEnough E dim dimR K` for every `K` with
  `3 · dim · logB ≤ K · dimR · logDen + dimR · logDen`, from `1 ≤ dim`, `1 ≤ logDen`, the rate guard
  `2 · dimR ≤ 5 · dim` and `logEnough`.
* `decay_enough_at_step_count`: the same at `K = stepCount dim dimR logB logDen`, with `1 ≤ dimR`.
* `selected_family_of_log`: `SpreadSelectionFamily.selected_family_at_step_count` with `decayEnough`
  replaced by the rate guard and `logEnough (rankFactor N level) logB logDen`.

Proof of `decay_enough_of_count`. By `SpreadDecayLogCore.decay_of_scaled_power` with `q = 5 dim`,
`p = 2 dimR`, `s = logDen` it suffices that
`(E + 1) ^ (5 dim · logDen) ≤ (8/3) ^ (2 dimR · K · logDen)`. The count and the rate guard give
`6 · logB · dim ≤ 2 dimR · K · logDen + 5 · logDen · dim`, and `logEnough` raised to the power `dim`
is `(E + 1) ^ (5 dim · logDen) ≤ (8/3) ^ (6 · logB · dim - 5 · logDen · dim)` (`transfer`).

Comparison with the source proof. There the hypothesis is `log (E + 1) ≤ (6/5) log b - 1` (`h_log` in
`New.Data.enough_forms`, by `New.Data.le_of_hasLogBound`), used through `1 - y ≤ exp (-y)` and
`l · rate ≤ 1 + log (E + 1)`. Here the right side is multiplied by `log (8/3) ≈ 0.9808`, because the
decay is compared with the rational base `8/3` in place of `e` (`SpreadDecayLogBase`), and `log b`
is the arithmetic logarithm `L = logB / logDen`. The term `- 1` has the same origin in both: the
rounding of the number of steps costs at most one unit of `K · rate`, and `rate ≤ 1`. The hypothesis
of the source proof does not imply `logEnough`, even for `L = log b`: the implication fails exactly
when `log (8/3) · ((6/5) L - 1) < log (E + 1) ≤ (6/5) L - 1`. For the instance of the source proof,
`E + 1 = 2 x₁² b + 1` with `10⁶ · log x₁ ≤ log b`, one has
`log (E + 1) ≤ (1 + 2 · 10⁻⁶) log b + log 3`, and `logEnough` with `L = log b` holds as soon as
`0.17 · log b ≥ 2.1`. The constant `3` of the translate count is kept.

The rate guard `2 · dimR ≤ 5 · dim` is `h_rate_le` of
`New.IsSpread.exists_few_le_finrank_iSup_range`, where it follows from the first greedy step. It
cannot be dropped: for `2 · dimR ≥ 5 · dim` the formula `decayEnough` says `1 ≤ K` or `E = 0`, which
`logEnough` does not control. It follows from `dimR ≤ dim` (`rate_of_le`).

Not proved here: `logEnough` and the rate guard are hypotheses, as are `rankSequence` and `spreadDecay`
in `selected_family_of_log`. `logEnough` is stated on `logB`, `logDen` and not on the weight base `b`:
the existing bounds between the harmonic logarithm and `b`
(`PrimeRemainderAdmissibleScale.cutoff_log_dyadic_bounds`) give only `J / 2 ≤ L` for `2 ^ J ≤ b`, that
is `(8/3) ^ (6 L) ≥ b ^ 4.24` up to a constant, while `E + 1 > b` when the level of the rank fraction
is `b`. `SpreadDecayLogBridge` reduces `logEnough` to a lower bound of `L` in the base `3`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogCount

open_ipra
open SpreadDecayLogCore (decay_of_scaled_power one_le_eight one_le_three three_le_eight)
open SpreadSelectionCount (decayEnough spreadDecay stepCount)
open SpreadSelectionDecay (rankSequence)
open SpreadSelectionFamily (selection selected_family_at_step_count)
open TerminalLongFormBudget (rankFactor)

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
  ipra_le 2 * sl h + 3 * 𝔞 dim

/-- Moving exponents: if `A + C = B + D` and `X · (8/3) ^ C ≤ (8/3) ^ B`, then
`X ≤ (8/3) ^ A`. -/
theorem transfer (X A B C D : PTm n)
    (e : Γ ⊢[PRAAx] A + C ≐ B + D)
    (h : Γ ⊢[PRAAx] le (pw (num 8) C * X * pw (num 3) B) (pw (num 8) B * pw (num 3) C)) :
    Γ ⊢[PRAAx] le (X * pw (num 3) A) (pw (num 8) A) := by
  have eq3 : Γ ⊢[PRAAx] pw (num 3) A * pw (num 3) C ≐ pw (num 3) B * pw (num 3) D :=
    (pw_add (num 3) A C).eqSymm.eqTrans
      ((congrAp2 powF e (.eqRefl (num 3))).eqTrans (pw_add (num 3) B D))
  have eq8 : Γ ⊢[PRAAx] pw (num 8) A * pw (num 8) C ≐ pw (num 8) B * pw (num 8) D :=
    (pw_add (num 8) A C).eqSymm.eqTrans
      ((congrAp2 powF e (.eqRefl (num 8))).eqTrans (pw_add (num 8) B D))
  have hd : Γ ⊢[PRAAx] le (pw (num 3) D) (pw (num 8) D) := pw_le_pw D three_le_eight
  have scaled : Γ ⊢[PRAAx] le ((pw (num 8) C * pw (num 3) B) * (X * pw (num 3) A))
      ((pw (num 8) C * pw (num 3) B) * pw (num 8) A) := by
    ipra_le 𝔞 (pw (num 3) B) * 𝔞 (pw (num 8) B) * sl hd + 𝔞 (pw (num 3) A) * sl h with
      𝔞 (pw (num 3) B) * natEq eq8 - 𝔞 (pw (num 8) B) * natEq eq3
  exact Common.mul_cancel_le
    (Common.one_le_mul (pw (num 8) C) (pw (num 3) B) (pw_one_le one_le_eight C)
      (pw_one_le one_le_three B)) scaled

/-- **The power inequality from the logarithm inequality, for a number of steps above the count.**
`K` is any number of steps with `3 · dim · logB ≤ (K + 1) · dimR · logDen`. -/
theorem decay_enough_of_count (E dim dimR logB logDen K : PTm n)
    (hdim : Γ ⊢[PRAAx] le one dim) (hD : Γ ⊢[PRAAx] le one logDen)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim))
    (lower : Γ ⊢[PRAAx] le (num 3 * dim * logB) (K * dimR * logDen + dimR * logDen))
    (log : Γ ⊢[PRAAx] logEnough E logB logDen) :
    Γ ⊢[PRAAx] decayEnough E dim dimR K := by
  have hq : Γ ⊢[PRAAx] le one (num 5 * dim) := by ipra_le 4 * 𝔞 dim + sl hdim
  -- The logarithm inequality raised to the power `dim`.
  have raised : Γ ⊢[PRAAx] le
      (pw (pw (num 8 * (E + one)) (num 5 * logDen) * pw (num 3) (num 6 * logB)) dim)
      (pw (pw (num 8) (num 6 * logB) * pw (num 3) (num 5 * logDen)) dim) := pw_le_pw dim log
  have ex : Γ ⊢[PRAAx] num 5 * logDen * dim ≐ num 5 * dim * logDen := by ipra_ring
  have el : Γ ⊢[PRAAx]
      pw (pw (num 8 * (E + one)) (num 5 * logDen) * pw (num 3) (num 6 * logB)) dim ≐
        pw (num 8) (num 5 * logDen * dim) * pw (E + one) (num 5 * dim * logDen) *
          pw (num 3) (num 6 * logB * dim) :=
    (pw_mul_bases (pw (num 8 * (E + one)) (num 5 * logDen)) (pw (num 3) (num 6 * logB)) dim).eqTrans
      (congrMul
        ((pw_pow (num 8 * (E + one)) (num 5 * logDen) dim).eqTrans
          ((pw_mul_bases (num 8) (E + one) (num 5 * logDen * dim)).eqTrans
            (congrMul (.eqRefl (pw (num 8) (num 5 * logDen * dim)))
              (congrAp2 powF ex (.eqRefl (E + one))))))
        (pw_pow (num 3) (num 6 * logB) dim))
  have er : Γ ⊢[PRAAx]
      pw (pw (num 8) (num 6 * logB) * pw (num 3) (num 5 * logDen)) dim ≐
        pw (num 8) (num 6 * logB * dim) * pw (num 3) (num 5 * logDen * dim) :=
    (pw_mul_bases (pw (num 8) (num 6 * logB)) (pw (num 3) (num 5 * logDen)) dim).eqTrans
      (congrMul (pw_pow (num 8) (num 6 * logB) dim) (pw_pow (num 3) (num 5 * logDen) dim))
  have atDim : Γ ⊢[PRAAx] le
      (pw (num 8) (num 5 * logDen * dim) * pw (E + one) (num 5 * dim * logDen) *
        pw (num 3) (num 6 * logB * dim))
      (pw (num 8) (num 6 * logB * dim) * pw (num 3) (num 5 * logDen * dim)) :=
    le_congr el er raised
  -- The count and the rate guard.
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
    Division.lt_mul_succ_quo (Common.pos_of_one_le (Common.one_le_mul dimR logDen hR hD))
  have lower : Γ ⊢[PRAAx] le (num 3 * dim * logB)
      (stepCount dim dimR logB logDen * dimR * logDen + dimR * logDen) := by
    unfold stepCount
    exact le_congr (.eqRefl _) (by ipra_ring) (le_of_lt above)
  exact decay_enough_of_count E dim dimR logB logDen (stepCount dim dimR logB logDen)
    hdim hD rate lower log

/-- **The selected family from the logarithm inequality.** This is
`SpreadSelectionFamily.selected_family_at_step_count` with `decayEnough` replaced by the rate guard
and `logEnough`. -/
theorem selected_family_of_log (ρ : PTm 2) (N level dim dimR logB logDen x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le one level)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim))
    (seq : Γ ⊢[PRAAx] rankSequence ρ (stepCount dim dimR logB logDen) dim x)
    (spread : Γ ⊢[PRAAx]
      spreadDecay ρ (stepCount dim dimR logB logDen) (rankFactor N level) dim dimR x)
    (log : Γ ⊢[PRAAx] logEnough (rankFactor N level) logB logDen) :
    Γ ⊢[PRAAx] selection N level dim dimR logB logDen
      (inst2 ρ (stepCount dim dimR logB logDen) x) (stepCount dim dimR logB logDen) :=
  selected_family_at_step_count ρ N level dim dimR logB logDen x hN hLevel hdim hR hD seq spread
    (decay_enough_at_step_count (rankFactor N level) dim dimR logB logDen hdim hR hD rate log)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogCount
