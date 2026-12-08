import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogTelescope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogLevel

/-!
# The logarithm inequality at the weight base

`SpreadDecayLogCount.logEnough E logB logDen` is `((8/3) (E + 1)) ^ 5 ≤ (8/3) ^ (6 L)` with
`L = logB / logDen`. This module proves it at the terms of the terminal comparison: the weight base
`b = weightBase q N`, the numerator `E = rankFactor N b = 2 N² b` of the rank fraction, and the
harmonic logarithm of `b` at the mesh `M`, `logB = logNum M F b`, `logDen = F = (weightBaseHorizon M N)!`.
For arbitrary terms `M`, `q`, `N` in an arbitrary context:

* `base_three_lower_at_weight_base`: `(M b + 1) ^ F ≤ 3 ^ logB · (M + 1) ^ F`, from `1 ≤ q ≤ N`,
  `1 ≤ N`.
* `log_enough_at_weight_base`: `logEnough (rankFactor N b) logB F`, from `1 ≤ M`, `1 ≤ q ≤ N`,
  `2 ≤ N`.
* `decay_enough_at_weight_base`: `decayEnough (rankFactor N b) dim dimR K` at
  `K = stepCount dim dimR logB F`, with `1 ≤ dim`, `1 ≤ dimR` and the rate guard
  `2 · dimR ≤ 5 · dim` in addition.
* `selected_family_at_weight_base`: `SpreadSelectionFamily.selection N b dim dimR logB F (ρ(K)) K`
  for a rank sequence `ρ`, with `rankSequence` and `spreadDecay` at `K` in addition.

Proof. `SpreadDecayLogBridge.log_enough_of_base_three` at `u = M b + 1`, `v = M + 1`, with
`SpreadWeightLogTelescope.base_three_lower_weight` (the factorial of the horizon is divisible by
every `j ≤ M b`, `SpreadWeightLogLevel.weight_base_horizon`) and
`SpreadWeightLogLevel.level_enough_at_weight_base`.

Not proved here: the rate guard `2 · dimR ≤ 5 · dim` (see `SpreadWeightLogRate`), `rankSequence`
and `spreadDecay` are hypotheses. The guards `1 ≤ M`, `1 ≤ q ≤ N`, `2 ≤ N` are inequalities between
terms; `SpreadWeightLogNear` derives them at the arguments of the terminal comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogEnough

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open PrimeRemainderAdmissibleMultiple (weightBase weightBaseHorizon)
open PrimeRemainderHarmonicBound (logNum)
open SpreadDecayLogBridge (baseThreeLower log_enough_of_base_three)
open SpreadDecayLogCount (logEnough selected_family_of_log)
open SpreadSelectionCount (decayEnough spreadDecay stepCount)
open SpreadSelectionDecay (rankSequence)
open SpreadSelectionFamily (selection)
open SpreadWeightLogLevel (level_enough_at_weight_base one_le_weight_base weight_base_horizon)
open SpreadWeightLogTelescope (base_three_lower_weight)
open TerminalLongFormBudget (rankFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The harmonic logarithm of the weight base in the base `3`.**
`(M b + 1) ^ F ≤ 3 ^ logB · (M + 1) ^ F`. -/
theorem base_three_lower_at_weight_base (M q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] baseThreeLower (succ (M * weightBase q N)) (succ M)
      (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
      (fact (weightBaseHorizon M N)) :=
  base_three_lower_weight M (weightBase q N) (weightBaseHorizon M N)
    (one_le_weight_base q N hq hN conductor) (weight_base_horizon M q N hq hN conductor)

/-- **The logarithm inequality at the weight base.** -/
theorem log_enough_at_weight_base (M q N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] logEnough (rankFactor N (weightBase q N))
      (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
      (fact (weightBaseHorizon M N)) :=
  log_enough_of_base_three (rankFactor N (weightBase q N)) (succ (M * weightBase q N)) (succ M)
    (logNum M (fact (weightBaseHorizon M N)) (weightBase q N)) (fact (weightBaseHorizon M N))
    (Common.one_le_succ M)
    (base_three_lower_at_weight_base M q N hq (le_trans Common.one_le_two hN) conductor)
    (level_enough_at_weight_base M q N hM hq hN conductor)

/-- **The power inequality of the greedy selection at the weight base**, at the number of
translates allowed by the count. -/
theorem decay_enough_at_weight_base (M q N dim dimR : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N)
    (hdim : Γ ⊢[PRAAx] le one dim) (hR : Γ ⊢[PRAAx] le one dimR)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim)) :
    Γ ⊢[PRAAx] decayEnough (rankFactor N (weightBase q N)) dim dimR
      (stepCount dim dimR (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
        (fact (weightBaseHorizon M N))) :=
  SpreadDecayLogCount.decay_enough_at_step_count (rankFactor N (weightBase q N)) dim dimR
    (logNum M (fact (weightBaseHorizon M N)) (weightBase q N)) (fact (weightBaseHorizon M N))
    hdim hR (factorial_positive (weightBaseHorizon M N)) rate
    (log_enough_at_weight_base M q N hM hq hN conductor)

/-- **The selected family at the weight base.** The rank fraction `(2 N² b) · dim ≤ (2 N² b + 1) · r`,
`1 ≤ r ≤ dim` and the translate count, at the rank `r = ρ(K)` after
`K = stepCount dim dimR logB F` steps. -/
theorem selected_family_at_weight_base (ρ : PTm 2) (M q N dim dimR x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N)
    (hdim : Γ ⊢[PRAAx] le one dim) (hR : Γ ⊢[PRAAx] le one dimR)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim))
    (seq : Γ ⊢[PRAAx] rankSequence ρ
      (stepCount dim dimR (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
        (fact (weightBaseHorizon M N))) dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ
      (stepCount dim dimR (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
        (fact (weightBaseHorizon M N))) (rankFactor N (weightBase q N)) dim dimR x) :
    Γ ⊢[PRAAx] selection N (weightBase q N) dim dimR
      (logNum M (fact (weightBaseHorizon M N)) (weightBase q N)) (fact (weightBaseHorizon M N))
      (inst2 ρ (stepCount dim dimR (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
        (fact (weightBaseHorizon M N))) x)
      (stepCount dim dimR (logNum M (fact (weightBaseHorizon M N)) (weightBase q N))
        (fact (weightBaseHorizon M N))) :=
  selected_family_of_log ρ N (weightBase q N) dim dimR
    (logNum M (fact (weightBaseHorizon M N)) (weightBase q N)) (fact (weightBaseHorizon M N)) x
    (le_trans Common.one_le_two hN)
    (one_le_weight_base q N hq (le_trans Common.one_le_two hN) conductor)
    hdim hR (factorial_positive (weightBaseHorizon M N)) rate seq spread
    (log_enough_at_weight_base M q N hM hq hN conductor)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogEnough
