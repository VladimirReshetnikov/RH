import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogEnough
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinNearBound

/-!
# The logarithm inequality at the arguments of the terminal comparison

`TerminalJoinNearBound` fixes the arguments of the terminal comparison: the selected far cutoff
`N = farCutoff s n t`, the conductor `q = conductor s.leftModulus n`, the weight base
`b = base s n t = weightBase q N`, and its arithmetic logarithm
`baseLogNum s n t M / baseLogDen s n t M`. This module derives the guards of
`SpreadWeightLogEnough` at these arguments from the public guards of the cofinal near bound (the two
source guards and the cutoff floor `cutoffWithPlaces s t ≤ n`) and concludes, in a context of one
free variable:

* `log_enough_at_log_terms`: `logEnough (rankFactor N (weightBase q N)) (logNumerator M q N)
  (logDenominator M N)` for arbitrary terms with `1 ≤ M`, `1 ≤ q ≤ N`, `2 ≤ N`;
* `selected_cutoff_guards`: `2 ≤ N`, `1 ≤ q`, `q ≤ N` at the selected cutoff of the paired window
  (from `2 ^ (a²) ≤ N` of `PrimeRemainderPairedIntegerWindow.paired_integer_window` and
  `PrimeRemainderAdmissibleConductor.selected_conductor`);
* `far_cutoff_guards`: the same at `farCutoff s n t`;
* `near_base_three_lower`: `(M b + 1) ^ logDen ≤ 3 ^ logB · (M + 1) ^ logDen`;
* `near_log_enough`: `logEnough (rankFactor N b) logB logDen`, from the public guards and `1 ≤ M`;
* `near_decay_enough`: `decayEnough (rankFactor N b) dim dimR (stepCount dim dimR logB logDen)`, with
  `1 ≤ dim`, `1 ≤ dimR` and the rate guard `2 · dimR ≤ 5 · dim` in addition;
* `near_selection`: the selection (rank fraction, `1 ≤ r ≤ dim`, translate count) at the rank
  `r = ρ(K)`, `K = stepCount dim dimR logB logDen`, of a rank sequence `ρ`, with `rankSequence` and
  `spreadDecay` at `K` in addition;
* `near_selection_of_first_step`: the same with the rate guard replaced by the rank sequence and the
  spread inequality of the first step and the start condition (`SpreadWeightLogRate`);
* `near_rank_fraction`, `near_translate_count`: the first and the last conjunct in the shapes
  `TerminalJoinNearBound.rankFraction`, `TerminalJoinNearBound.translateCount`.

Not proved here: the rate guard (or the hypotheses of the first step), `rankSequence` and
`spreadDecay` are hypotheses, and no rank sequence `ρ` is constructed. `logEnough` has no hypothesis
beyond the public guards and `1 ≤ M`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogNear

open_ipra
open PrimeRemainderAdmissibleConductor (conductor selected_conductor)
open PrimeRemainderAdmissibleRanks (place_ratio_payment)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor)
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadDecayLogBridge (baseThreeLower)
open SpreadDecayLogCount (logEnough)
open SpreadSelectionCount (decayEnough spreadDecay stepCount)
open SpreadSelectionDecay (rankSequence)
open SpreadSelectionFamily (selection)
open SpreadWeightLogEnough
  (base_three_lower_at_weight_base decay_enough_at_weight_base log_enough_at_weight_base
    selected_family_at_weight_base)
open SpreadWeightLogRate (rate_of_first_step)
open TerminalJoinNearBound
  (base baseLogDen baseLogNum farCutoff placeCount rankFraction translateCount)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)}

/-! ### The named logarithm terms -/

/-- **The logarithm inequality at the named logarithm of the weight base**, for arbitrary terms
`M`, `q`, `N` of one free variable: `logEnough (rankFactor N b) (logNumerator M q N)
(logDenominator M N)` with `b = weightBase q N`. -/
theorem log_enough_at_log_terms (M q N : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] logEnough (rankFactor N (weightBase q N)) (logNumerator M q N)
      (logDenominator M N) :=
  log_enough_at_weight_base M q N hM hq hN conductor

/-! ### The guards at the selected cutoff -/

/-- The selected cutoff of the paired window is at least two, and the conductor is positive and at
most the selected cutoff. -/
theorem selected_cutoff_guards (s : Inputs) (n t u c a₀ : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6))) :
    Γ ⊢[PRAAx] le two (selectedCutoff (atNear s n t) u c) ⋏
      le one (conductor s.leftModulus n) ⋏
      le (conductor s.leftModulus n) (selectedCutoff (atNear s n t) u c) := by
  let config := atNear s n t
  let a := config.geometry.scale
  let N := selectedCutoff config u c
  have guards := cofinal_guards s n t large
  have scaleRoom := guards.andE₂.andE₂.andE₂.andE₂.andE₂
  have ha : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_succ (num 62500)) scaleRoom.andE₁
  have place := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces
    guards.andE₂.andE₂.andE₂.andE₁
  have window := paired_integer_window config u c srcF srcG guards.andE₂.andE₁ hu place
  have far : Γ ⊢[PRAAx] le (pw two (pw a two)) N := window.andE₁.andE₁
  have twoN : Γ ⊢[PRAAx] le two N :=
    le_trans
      (le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (pw_one_le ha two))) far
  have hq := selected_conductor s n t u c a₀ srcF srcG large hu smallScale smallPlaces
  exact .andI twoN (.andI hq.andE₁ hq.andE₂)

/-- The guards at the far cutoff of the terminal comparison, from the public guards. -/
theorem far_cutoff_guards (s : Inputs) (n t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n) :
    Γ ⊢[PRAAx] le two (farCutoff s n t) ⋏ le one (conductor s.leftModulus n) ⋏
      le (conductor s.leftModulus n) (farCutoff s n t) := by
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s n t baseLarge (radix_room s n t large)
  exact selected_cutoff_guards s n t (placeCount s n t) (totalPlaceCount n)
    (atNear s n t).geometry.scale srcF srcG baseLarge ratio.andE₁ (le_refl _) ratio.andE₂

/-! ### The logarithm inequality -/

/-- **The arithmetic logarithm of the weight base in the base `3`**, at the arguments of the
terminal comparison. -/
theorem near_base_three_lower (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n) :
    Γ ⊢[PRAAx] baseThreeLower (succ (M * base s n t)) (succ M) (baseLogNum s n t M)
      (baseLogDen s n t M) := by
  have g := far_cutoff_guards s n t srcF srcG large
  exact base_three_lower_at_weight_base M (conductor s.leftModulus n) (farCutoff s n t)
    g.andE₂.andE₁ (le_trans Common.one_le_two g.andE₁) g.andE₂.andE₂

/-- **The logarithm inequality at the arguments of the terminal comparison**, from the public
guards. -/
theorem near_log_enough (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] logEnough (rankFactor (farCutoff s n t) (base s n t)) (baseLogNum s n t M)
      (baseLogDen s n t M) := by
  have g := far_cutoff_guards s n t srcF srcG large
  exact log_enough_at_weight_base M (conductor s.leftModulus n) (farCutoff s n t) hM
    g.andE₂.andE₁ g.andE₁ g.andE₂.andE₂

/-- **The power inequality of the greedy selection at the arguments of the terminal comparison.** -/
theorem near_decay_enough (s : Inputs) (n t M dim dimR : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hdim : Γ ⊢[PRAAx] le one dim) (hR : Γ ⊢[PRAAx] le one dimR)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim)) :
    Γ ⊢[PRAAx] decayEnough (rankFactor (farCutoff s n t) (base s n t)) dim dimR
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) := by
  have g := far_cutoff_guards s n t srcF srcG large
  exact decay_enough_at_weight_base M (conductor s.leftModulus n) (farCutoff s n t) dim dimR hM
    g.andE₂.andE₁ g.andE₁ g.andE₂.andE₂ hdim hR rate

/-! ### The selected family -/

/-- **The selected family at the arguments of the terminal comparison.** -/
theorem near_selection (s : Inputs) (ρ : PTm 2) (n t M dim dimR x : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hdim : Γ ⊢[PRAAx] le one dim) (hR : Γ ⊢[PRAAx] le one dimR)
    (rate : Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim))
    (seq : Γ ⊢[PRAAx] rankSequence ρ
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M))
      (rankFactor (farCutoff s n t) (base s n t)) dim dimR x) :
    Γ ⊢[PRAAx] selection (farCutoff s n t) (base s n t) dim dimR (baseLogNum s n t M)
      (baseLogDen s n t M)
      (inst2 ρ (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) x)
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) := by
  have g := far_cutoff_guards s n t srcF srcG large
  exact selected_family_at_weight_base ρ M (conductor s.leftModulus n) (farCutoff s n t) dim dimR x
    hM g.andE₂.andE₁ g.andE₁ g.andE₂.andE₂ hdim hR rate seq spread

/-- **The selected family with the rate guard derived from the first greedy step.** -/
theorem near_selection_of_first_step (s : Inputs) (ρ : PTm 2) (n t M dim dimR x : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hdim : Γ ⊢[PRAAx] le one dim) (hR : Γ ⊢[PRAAx] le one dimR)
    (firstSeq : Γ ⊢[PRAAx] rankSequence ρ one dim x)
    (firstSpread : Γ ⊢[PRAAx] spreadDecay ρ one (rankFactor (farCutoff s n t) (base s n t)) dim
      dimR x)
    (start : Γ ⊢[PRAAx] lt
      ((rankFactor (farCutoff s n t) (base s n t) + one) * inst2 ρ zero x)
      (rankFactor (farCutoff s n t) (base s n t) * dim))
    (seq : Γ ⊢[PRAAx] rankSequence ρ
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M))
      (rankFactor (farCutoff s n t) (base s n t)) dim dimR x) :
    Γ ⊢[PRAAx] selection (farCutoff s n t) (base s n t) dim dimR (baseLogNum s n t M)
      (baseLogDen s n t M)
      (inst2 ρ (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) x)
      (stepCount dim dimR (baseLogNum s n t M) (baseLogDen s n t M)) :=
  near_selection s ρ n t M dim dimR x srcF srcG large hM hdim hR
    (rate_of_first_step ρ one (rankFactor (farCutoff s n t) (base s n t)) dim dimR x (le_refl one)
      firstSeq firstSpread start)
    seq spread

/-- The rank fraction of a selection, in the shape of `TerminalJoinNearBound.rankFraction`. -/
theorem near_rank_fraction (s : Inputs) (n t M dim dimR r translates : PTm 1)
    (sel : Γ ⊢[PRAAx] selection (farCutoff s n t) (base s n t) dim dimR (baseLogNum s n t M)
      (baseLogDen s n t M) r translates) :
    Γ ⊢[PRAAx] rankFraction s n t r dim :=
  sel.andE₁

/-- The translate count of a selection, in the shape of `TerminalJoinNearBound.translateCount`. -/
theorem near_translate_count (s : Inputs) (n t M dim dimR r translates : PTm 1)
    (sel : Γ ⊢[PRAAx] selection (farCutoff s n t) (base s n t) dim dimR (baseLogNum s n t M)
      (baseLogDen s n t M) r translates) :
    Γ ⊢[PRAAx] translateCount s n t M translates dimR dim :=
  sel.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogNear
