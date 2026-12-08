import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalLongFormBudget

/-!
# The selected family: rank fraction, rank bounds and translate count

The terminal comparison needs, on one selected family of translated forms, a rank `r` and a number
of translates `t` with

* the rank fraction `(2 N² · level) · dim ≤ (2 N² · level + 1) · r`
  (`rank` of `TerminalLongFormBudget.completion_budget`, `h` of
  `TerminalSignedComparison.original_rank_budget`, first conjunct of
  `PrimeRemainderPairedNearBound.terminalComparisons`);
* `1 ≤ r` and `r ≤ dim` (`hr`, `hrv` of the same consumers);
* the translate count `t · dimR · logDen ≤ 3 · dim · logB`
  (`count` of `EffectiveIndexPayment.index_charge_pay`).

`selection N level dim dimR logB logDen r t` is the conjunction of these four formulas. This module
derives it, for arbitrary terms in an arbitrary context, at `r = ρ(K)` and `t = K` for a rank
sequence `ρ`, with the rank fraction numerator `E = 2 N² · level`:

* `selected_family`: for any number of steps `K` that satisfies the count;
* `selected_family_at_step_count`: for `K = stepCount dim dimR logB logDen`, the largest number of
  steps allowed by the count, where the count is derived.

Remaining hypotheses of `selected_family_at_step_count`, all at `K = stepCount …`:
`1 ≤ N`, `1 ≤ level`, `1 ≤ dim`, `1 ≤ dimR`, `1 ≤ logDen`;
`SpreadSelectionDecay.rankSequence` (the rank is at most `dim` and nondecreasing);
`SpreadSelectionCount.spreadDecay` (the spread inequality of the greedy step);
`SpreadSelectionCount.decayEnough` (`(E + 1) · (5 dim ∸ 2 dimR) ^ K ≤ (5 dim) ^ K`).
None of the three is proved here, and no rank sequence `ρ` is constructed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionFamily

open_ipra
open SpreadSelectionDecay (rankSequence rank_le_of_sequence one_le_rank)
open SpreadSelectionCount (spreadDecay decayEnough rank_fraction stepCount step_count_le)
open TerminalLongFormBudget (rankFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rank fraction, the two rank bounds and the translate count of a selected family of rank
`r` with `t` translates, in the shapes of the hypotheses of the terminal comparison. -/
def selection (N level dim dimR logB logDen r t : PTm n) : Fm PTm n :=
  le (rankFactor N level * dim) ((rankFactor N level + one) * r) ⋏ le one r ⋏ le r dim ⋏
    le (t * dimR * logDen) (num 3 * dim * logB)

theorem one_le_rank_factor (N level : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le one level) :
    Γ ⊢[PRAAx] le one (rankFactor N level) := by
  unfold rankFactor
  exact Common.one_le_mul (two * (N * N)) level
    (Common.one_le_mul two (N * N) Common.one_le_two (Common.one_le_mul N N hN hN)) hLevel

/-- The rank fraction at the rank after `K` steps. -/
theorem selected_rank (ρ : PTm 2) (N level dim dimR K x : PTm n)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ K (rankFactor N level) dim dimR x)
    (enough : Γ ⊢[PRAAx] decayEnough (rankFactor N level) dim dimR K) :
    Γ ⊢[PRAAx] le (rankFactor N level * dim) ((rankFactor N level + one) * inst2 ρ K x) :=
  rank_fraction ρ K (rankFactor N level) dim dimR x hdim seq spread enough

/-- **The selected family after `K` steps.** -/
theorem selected_family (ρ : PTm 2) (N level dim dimR logB logDen K x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le one level)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ K (rankFactor N level) dim dimR x)
    (enough : Γ ⊢[PRAAx] decayEnough (rankFactor N level) dim dimR K)
    (count : Γ ⊢[PRAAx] le (K * dimR * logDen) (num 3 * dim * logB)) :
    Γ ⊢[PRAAx] selection N level dim dimR logB logDen (inst2 ρ K x) K := by
  have rank := selected_rank ρ N level dim dimR K x hdim seq spread enough
  have positive : Γ ⊢[PRAAx] le one (inst2 ρ K x) :=
    one_le_rank (rankFactor N level) (rankFactor N level + one) dim (inst2 ρ K x)
      (one_le_rank_factor N level hN hLevel) hdim rank
  have bounded : Γ ⊢[PRAAx] le (inst2 ρ K x) dim := rank_le_of_sequence ρ K dim x seq
  exact .andI rank (.andI positive (.andI bounded count))

/-- **The selected family at the largest number of translates allowed by the count.** The
translate count is derived; the spread inequality and the power inequality `decayEnough` at this
number of steps are the hypotheses. -/
theorem selected_family_at_step_count (ρ : PTm 2) (N level dim dimR logB logDen x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le one level)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (seq : Γ ⊢[PRAAx] rankSequence ρ (stepCount dim dimR logB logDen) dim x)
    (spread : Γ ⊢[PRAAx]
      spreadDecay ρ (stepCount dim dimR logB logDen) (rankFactor N level) dim dimR x)
    (enough : Γ ⊢[PRAAx]
      decayEnough (rankFactor N level) dim dimR (stepCount dim dimR logB logDen)) :
    Γ ⊢[PRAAx] selection N level dim dimR logB logDen
      (inst2 ρ (stepCount dim dimR logB logDen) x) (stepCount dim dimR logB logDen) :=
  selected_family ρ N level dim dimR logB logDen (stepCount dim dimR logB logDen) x hN hLevel hdim
    seq spread enough (step_count_le dim dimR logB logDen hR hD)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionFamily
