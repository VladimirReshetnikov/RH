import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelPowerWindow
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared
import IPRADerivations.Foundations.PowerTactics

/-!
# The rounded window of the final level as a dyadic window with a free start

The final level selects a prime in the closed integer interval
`[roundUp U V E, FinalLevelPowerWindow.upper U V E W]`, where `roundUp U V E` is the least positive
integer `L` with `U ≤ V · L^E` and `upper U V E W = roundUp U V E · 2^W`. This module places that
interval among the dyadic windows `[L, 2^W · L]` of `PrimeWindowSupplyReduction.startSupply`, for
arbitrary terms in an arbitrary context.

* `root_le`: `a^E ≤ c^E` and `1 ≤ E` give `a ≤ c`.
* `round_up_between`: if `V · B^E ≤ U ≤ V · C^E` with `1 ≤ V`, `1 ≤ E`, `1 ≤ B`, then
  `B ≤ roundUp U V E ≤ 2 · C`.
* `rounded_interval_of_start_supply`: `startSupply Q W A` and the two range guards
  `2^W ≤ roundUp U V E ≤ 2^(W^A)` give
  `intervalAvailable Q (roundUp U V E) (upper U V E W)`.
* `window_range`: for a base `b` with `2^W ≤ b ≤ 2^(W^13)`, a rank `m` with
  `1 ≤ m ≤ 4 · W^(k+1)`, a width `97 ≤ W` and an exponent `A ≥ k + 15`,
  `2^W ≤ b^m` and `2 · b^(24·m) ≤ 2^(W^A)`.

All statements are unconditional implications between the displayed inequalities. Nothing about
the terms of the final level is used here; the hypotheses of `window_range` are discharged in
`SelectedLevelCofinalSupply`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelRoundedRange

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared (pw_le_cancel)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp round_up_factor_two round_up_lower)
open PrimeWindowSupplyReduction (interval_available_mono startSupply start_supply_at)
open PrincipalLevelPrimeWindowScan (intervalAvailable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Roots of a positive order preserve the order: `a^E ≤ c^E` with `1 ≤ E` gives `a ≤ c`. -/
theorem root_le {a c E : PTm n} (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] le (pw a E) (pw c E)) : Γ ⊢[PRAAx] le a c := by
  have pos := Common.pos_of_one_le hE
  exact pw_le_cancel (k := pred E)
    (le_congr (congrAp2 powF pos (.eqRefl a)) (congrAp2 powF pos (.eqRefl c)) h)

/-- The rounded root of `U/V` lies between any `B` and twice any `C` whose `E`-th powers bracket
`U/V`. -/
theorem round_up_between (U V E B C : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B)
    (lo : Γ ⊢[PRAAx] le (V*pw B E) U) (hi : Γ ⊢[PRAAx] le U (V*pw C E)) :
    Γ ⊢[PRAAx] le B (roundUp U V E) ⋏ le (roundUp U V E) (two*C) := by
  let L := roundUp U V E
  have vPos := Common.pos_of_one_le hV
  have hU : Γ ⊢[PRAAx] le V U :=
    le_trans (le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V (pw_one_le hB E))) lo
  have below : Γ ⊢[PRAAx] le (V*pw B E) (V*pw L E) := le_trans lo (round_up_lower U V E hV hE)
  have above : Γ ⊢[PRAAx] le (V*pw L E) (V*pw (two*C) E) :=
    le_trans (round_up_factor_two U V E hU)
      (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left (pw two E) hi))
  exact .andI (root_le hE (mul_le_cancel_at vPos below)) (root_le hE (mul_le_cancel_at vPos above))

/-- The rounded interval is the dyadic window of width `W` started at the rounded root. -/
theorem rounded_interval_of_start_supply (Q U V E W A : PTm n)
    (supply : Γ ⊢[PRAAx] startSupply Q W A)
    (lo : Γ ⊢[PRAAx] le (pw two W) (roundUp U V E))
    (hi : Γ ⊢[PRAAx] le (roundUp U V E) (pw two (pw W A))) :
    Γ ⊢[PRAAx] intervalAvailable Q (roundUp U V E) (upper U V E W) :=
  interval_available_mono Q _ (pw two W*roundUp U V E) _ (upper U V E W) (le_refl _)
    (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _)) (start_supply_at Q W A (roundUp U V E) supply lo hi)

/-- The range of the powers of a base between `2^W` and `2^(W^13)` at a rank at most
`4 · W^(k+1)`. -/
theorem window_range (b m W k A : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (reserve : Γ ⊢[PRAAx] le (pw two W) b)
    (cap : Γ ⊢[PRAAx] le b (pw two (pw W (num 13))))
    (rank : Γ ⊢[PRAAx] le m (num 4*pw W (succ k)))
    (wide : Γ ⊢[PRAAx] le (num 97) W)
    (hA : Γ ⊢[PRAAx] le (succ (num 13+succ k)) A) :
    Γ ⊢[PRAAx] le (pw two W) (pw b m) ⋏ le (two*pw b (num 24*m)) (pw two (pw W A)) := by
  have hW : Γ ⊢[PRAAx] le one W := by ipra_le! with [wide]
  have hX : Γ ⊢[PRAAx] le one (pw W (num 13+succ k)) := by ipra_pow_le with [hW]
  have hY : Γ ⊢[PRAAx] le (pw W (num 13)*(num 24*m)) (num 96*pw W (num 13+succ k)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left (pw W (num 13)) (mul_le_mul_left (num 24) rank))
  have step : Γ ⊢[PRAAx] le (succ (pw W (num 13)*(num 24*m))) (num 97*pw W (num 13+succ k)) := by
    ipra_le! with [hY, hX]
  have raise : Γ ⊢[PRAAx] le (succ (pw W (num 13)*(num 24*m))) (pw W A) :=
    le_trans step (le_trans (mul_le_mul_right _ wide) (by ipra_pow_le with [hA, hW]))
  exact .andI (le_trans reserve (le_base_pw hm))
    (le_trans (mul_le_mul_left two (pw_le_pw (num 24*m) cap)) (by ipra_pow_le with [raise]))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelRoundedRange
