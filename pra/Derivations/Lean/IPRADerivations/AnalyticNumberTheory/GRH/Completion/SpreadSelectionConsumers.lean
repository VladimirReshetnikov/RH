import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionShare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction

/-!
# The selected family in the hypotheses of the terminal comparison

`SpreadSelectionFamily.selection N level dim dimR logB logDen r t` is the conjunction of the rank
fraction, `1 ≤ r`, `r ≤ dim` and the translate count. This module applies the consumers of these
four formulas to it, which checks that their shapes agree literally:

* `rank_budget_of_selection`: `10 · dim ≤ 11 · r`
  (`TerminalSignedComparison.original_rank_budget`);
* `completion_budget_of_selection`: the auxiliary completion cost is at most `dim · levelNumerator`
  (`TerminalLongFormBudget.completion_budget`);
* `index_pay_of_selection`: the index charge of the `t` translates is at most three losses per
  target dimension (`EffectiveIndexPayment.index_charge_pay`);
* `lower_volume_of_selection`: the lower volume row from the height budget at this index charge
  (`EffectiveIndexPayment.lower_volume_of_index_charge`);
* `terminal_of_selection`: `PrimeRemainderPairedNearBound.terminalComparisons` from the selection at
  the selected cutoff, the rounding reserve and the two volume rows;
* `scalar_of_selection`: the scalar inequality `T ≤ W + 11 · U` of `TerminalScalarReduction` from the
  same data (`TerminalScalarReduction.scalar_of_terminal`), which uses `1 ≤ r` and `r ≤ dim`;
* `terminal_of_spread`: the same conclusion as `terminal_of_selection` at the rank
  `ρ(stepCount)` of a rank sequence, from the spread property in the form of `New.IsSpread`.

Remaining hypotheses of `terminal_of_spread`: the positivity guards; `rankSequence`; `spreadShare`
(the spread property, proved in the source proof by `New.Data.isSpread_goodPoincare`);
`decayEnough` at `stepCount`; and the rounding reserve and the two volume rows at the rank
`ρ(stepCount)`. None of them is proved here, and the rank sequence `ρ` is an arbitrary program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionConsumers

open_ipra
open EffectiveIndexPayment (indexCharge index_charge_pay lower_volume_of_index_charge)
open PrimeRemainderPairedNearBound (selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadSelectionCount (decayEnough stepCount)
open SpreadSelectionDecay (rankSequence)
open SpreadSelectionFamily (selection selected_family_at_step_count)
open SpreadSelectionShare (spreadShare spread_decay_of_share)
open TerminalLongFormBudget (completionCost completion_budget heightBudget rankFactor)
open TerminalScalarReduction (leftAmount lossUnit rightAmount scalar_of_terminal)
open TerminalSignedComparison (lowerVolume original_rank_budget upperVolume)

section Rows

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The ten-elevenths rank bound of the terminal comparison. -/
theorem rank_budget_of_selection (N level dim dimR logB logDen r t : PTm k)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (sel : Γ ⊢[PRAAx] selection N level dim dimR logB logDen r t) :
    Γ ⊢[PRAAx] le (num 10 * dim) (num 11 * r) :=
  original_rank_budget r dim N level sel.andE₂.andE₂.andE₁ hN hLevel sel.andE₁

/-- The auxiliary completion cost of the missing dimensions. -/
theorem completion_budget_of_selection (N level levelNumerator dim dimR logB logDen r t : PTm k)
    (sel : Γ ⊢[PRAAx] selection N level dim dimR logB logDen r t) :
    Γ ⊢[PRAAx] le (completionCost N level levelNumerator r dim) (dim * levelNumerator) :=
  completion_budget N level levelNumerator r dim sel.andE₂.andE₂.andE₁ sel.andE₁

/-- The index charge of the selected translates. -/
theorem index_pay_of_selection (N level dim dimR logB logDen r t A Z : PTm k)
    (sel : Γ ⊢[PRAAx] selection N level dim dimR logB logDen r t) :
    Γ ⊢[PRAAx] le (indexCharge t dimR A logB logDen Z)
      (num 3 * dim * ((A * pw logB (num 4)) * Z)) :=
  index_charge_pay t dimR dim A logB logDen Z sel.andE₂.andE₂.andE₂

/-- The lower volume row of the terminal comparison from the height budget at the index charge of
the selected translates. -/
theorem lower_volume_of_selection
    (N level levelNumerator dim dimR logB logDen r t H vp vm gp gm err A Z : PTm k)
    (sel : Γ ⊢[PRAAx] selection N level dim dimR logB logDen r t)
    (levelPay : Γ ⊢[PRAAx] le levelNumerator ((A * pw logB (num 4)) * Z))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r dim H ((A * pw logB (num 4)) * Z)
      vp vm gp gm (indexCharge t dimR A logB logDen Z) err) :
    Γ ⊢[PRAAx] lowerVolume r dim H ((A * pw logB (num 4)) * Z) vp vm gp gm err :=
  lower_volume_of_index_charge N level levelNumerator r dim H vp vm gp gm err t dimR A logB logDen Z
    sel.andE₂.andE₂.andE₁ sel.andE₁ levelPay sel.andE₂.andE₂.andE₂ height

end Rows

variable {Γ : List (Fm PTm 1)}

/-- The terminal comparison from a selection at the selected cutoff, the rounding reserve and the
two volume rows. -/
theorem terminal_of_selection (s : Inputs)
    (u c n m logB logDen dimR r t dim level height vp vm gp gm eu el : PTm 1)
    (sel : Γ ⊢[PRAAx] selection (selectedCutoff s u c) level dim dimR logB logDen r t)
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (upper : Γ ⊢[PRAAx] upperVolume r height (lossUnit s u c n logB) (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen) vp vm gp gm eu)
    (lower : Γ ⊢[PRAAx] lowerVolume r dim height (lossUnit s u c n logB) vp vm gp gm el) :
    Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height vp vm gp gm eu el :=
  .andI sel.andE₁ (.andI reserve (.andI upper lower))

/-- The scalar inequality of the terminal comparison from the same data. The two rank bounds of
the selection are used here. -/
theorem scalar_of_selection (s : Inputs)
    (u c n m logB logDen dimR r t dim level height vp vm gp gm eu el : PTm 1)
    (hN : Γ ⊢[PRAAx] le one (selectedCutoff s u c))
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (sel : Γ ⊢[PRAAx] selection (selectedCutoff s u c) level dim dimR logB logDen r t)
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (upper : Γ ⊢[PRAAx] upperVolume r height (lossUnit s u c n logB) (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen) vp vm gp gm eu)
    (lower : Γ ⊢[PRAAx] lowerVolume r dim height (lossUnit s u c n logB) vp vm gp gm el) :
    Γ ⊢[PRAAx] le (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen+num 11*lossUnit s u c n logB) :=
  scalar_of_terminal s u c n m logB logDen r dim level height vp vm gp gm eu el
    sel.andE₂.andE₁ sel.andE₂.andE₂.andE₁ hN hLevel
    (terminal_of_selection s u c n m logB logDen dimR r t dim level height vp vm gp gm eu el
      sel reserve upper lower)

/-- **The terminal comparison at the rank of the greedily selected family.** `ρ` is the rank
sequence, the number of translates is `stepCount dim dimR logB logDen`, and the selected rank is
`ρ` at that step. The spread property enters as `spreadShare`. -/
theorem terminal_of_spread (s : Inputs) (ρ : PTm 2)
    (u c n m logB logDen dimR dim level height vp vm gp gm eu el x : PTm 1)
    (hN : Γ ⊢[PRAAx] le one (selectedCutoff s u c))
    (hLevel : Γ ⊢[PRAAx] le one level)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (seq : Γ ⊢[PRAAx] rankSequence ρ (stepCount dim dimR logB logDen) dim x)
    (share : Γ ⊢[PRAAx] spreadShare ρ (stepCount dim dimR logB logDen)
      (rankFactor (selectedCutoff s u c) level) dim dimR x)
    (enough : Γ ⊢[PRAAx] decayEnough (rankFactor (selectedCutoff s u c) level) dim dimR
      (stepCount dim dimR logB logDen))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el))
      (inst2 ρ (stepCount dim dimR logB logDen) x*lossUnit s u c n logB))
    (upper : Γ ⊢[PRAAx] upperVolume (inst2 ρ (stepCount dim dimR logB logDen) x) height
      (lossUnit s u c n logB) (leftAmount s u c n m logDen) (rightAmount s u c n m logDen)
      vp vm gp gm eu)
    (lower : Γ ⊢[PRAAx] lowerVolume (inst2 ρ (stepCount dim dimR logB logDen) x) dim height
      (lossUnit s u c n logB) vp vm gp gm el) :
    Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen
      (inst2 ρ (stepCount dim dimR logB logDen) x) dim level height vp vm gp gm eu el :=
  terminal_of_selection s u c n m logB logDen dimR (inst2 ρ (stepCount dim dimR logB logDen) x)
    (stepCount dim dimR logB logDen) dim level height vp vm gp gm eu el
    (selected_family_at_step_count ρ (selectedCutoff s u c) level dim dimR logB logDen x
      hN hLevel hdim hR hD seq
      (spread_decay_of_share ρ (stepCount dim dimR logB logDen)
        (rankFactor (selectedCutoff s u c) level) dim dimR x share) enough)
    reserve upper lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionConsumers
