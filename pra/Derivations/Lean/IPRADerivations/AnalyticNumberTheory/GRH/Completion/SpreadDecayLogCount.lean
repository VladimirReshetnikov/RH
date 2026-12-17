import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricDecayLogBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionFamily
import IPRADerivations.Foundations.PowerTactics

/-!
# The power inequality of the greedy selection from a logarithm inequality

`SpreadSelectionCount.decayEnough E dim dimR K` is `(E + 1) · (5 dim ∸ 2 dimR) ^ K ≤ (5 dim) ^ K`.
The selection needs it at `K = stepCount dim dimR logB logDen = ⌊3 · dim · logB / (dimR · logDen)⌋`,
where `logB / logDen` is the arithmetic logarithm `L` of the weight base. This module re-exports
the general log-budget power inequalities from
`LeanProofs.IPRA.Analysis.GeometricDecayLogBudget` and specializes them to `selected_family_of_log`:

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
open SpreadSelectionCount (decayEnough spreadDecay stepCount)
open SpreadSelectionDecay (rankSequence)
open SpreadSelectionFamily (selection selected_family_at_step_count)
open TerminalLongFormBudget (rankFactor)

export LeanProofs.IPRA.Analysis.GeometricDecayLogBudget
  (logEnough rate_of_le transfer decay_enough_of_count decay_enough_at_step_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}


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
