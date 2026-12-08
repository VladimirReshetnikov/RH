import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogCount
import IPRADerivations.Foundations.PowerTactics

/-!
# The logarithm inequality from a lower bound of the logarithm in the base `3`

`SpreadDecayLogCount.logEnough E logB logDen` is `((8/3) (E + 1)) ^ 5 ≤ (8/3) ^ (6 L)` with
`L = logB / logDen`. This module splits it into a statement about the logarithm alone and a power
inequality that does not mention the logarithm. Let `u`, `v` be terms with `1 ≤ v`.

* `baseThreeLower u v logB logDen`: `u ^ logDen ≤ 3 ^ logB · v ^ logDen`, that is `u / v ≤ 3 ^ L`:
  the quotient `u / v` is a lower bound of the exponential of `L` in the base `3`.
* `levelEnough E u v`: `(8 (E + 1)) ^ 20 · v ^ 21 ≤ 3 ^ 20 · u ^ 21`, that is
  `((8/3) (E + 1)) ^ 20 ≤ (u / v) ^ 21`.
* `log_enough_of_base_three`: the two give `logEnough E logB logDen`.

Proof. `((8/3) (E + 1)) ^ (20 · logDen) ≤ (u / v) ^ (21 · logDen) ≤ 3 ^ (21 · logB)`, and
`3 ^ 21 ≤ (8/3) ^ 24` because `3 ^ 15 ≤ 8 ^ 8` (`three_fifteen`). So
`((8/3) (E + 1)) ^ (20 · logDen) ≤ (8/3) ^ (24 · logB)`; take the fourth root
(`SpreadDecayLogBinomial.le_of_pw_le_pw`).

The exponents `20` and `21` reflect `(8/3) ^ 6 ≥ 3 ^ (21/4)`: the base `3` of the logarithm bound is
converted to the base `8/3` of the decay with the exponent `5.25` in place of `6 · log (8/3) / log 3
≈ 5.357`.

Intended use, not carried out here. For the harmonic logarithm
`logB = logNumerator M q N = S (M b) F - S M F`, `logDen = F = (weightBaseHorizon M N)!` and the weight
base `b`, the bound `baseThreeLower (M · b + 1) (M + 1) logB logDen` is
`∏_{M < j ≤ M b} (1 + 1/j) ≤ 3 ^ (∑_{M < j ≤ M b} 1/j)`. It follows from `(j + 1) ^ j ≤ 3 · j ^ j`, the
divisibility of `F` by every `j ≤ M b`, and a telescoping product. With it, `levelEnough` at
`E = 2 N² b` is a power inequality between `N` and `b` alone: `(M b + 1) / (M + 1) ≥ b / 2`, so
`b ≥ 2 ^ 81 · N ^ 40` suffices.

Not proved here: `baseThreeLower` and `levelEnough` are hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBridge

open_ipra
open SpreadDecayLogBinomial (le_of_pw_le_pw)
open SpreadDecayLogCount (logEnough)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `u ^ logDen ≤ 3 ^ logB · v ^ logDen`: with `L = logB / logDen`, `u / v ≤ 3 ^ L`. -/
def baseThreeLower (u v logB logDen : PTm n) : Fm PTm n :=
  le (pw u logDen) (pw (num 3) logB * pw v logDen)

/-- `(8 (E + 1)) ^ 20 · v ^ 21 ≤ 3 ^ 20 · u ^ 21`: `((8/3) (E + 1)) ^ 20 ≤ (u / v) ^ 21`. -/
def levelEnough (E u v : PTm n) : Fm PTm n :=
  le (pw (num 8 * (E + one)) (num 20) * pw v (num 21)) (pw (num 3) (num 20) * pw u (num 21))

/-- `3 ^ 15 ≤ 8 ^ 8`: `14348907 ≤ 16777216`. -/
theorem three_fifteen : Γ ⊢[PRAAx] le (pw (num 3 : PTm n) (num 15)) (pw (num 8) (num 8)) := by
  ipra_pow_le

/-- **The logarithm inequality from a lower bound of the logarithm in the base `3`.** -/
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBridge
