import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogCount

/-!
# The rate guard from the first greedy step

`SpreadDecayLogCount.decay_enough_at_step_count` needs the rate guard `2 · dimR ≤ 5 · dim`. In the
source proof (`h_rate_le` in `New.IsSpread.exists_few_le_finrank_iSup_range`) it follows from the
first greedy step: the step from the zero subspace gains the share `2 dimR / (5 dim)` of the missing
dimension, and the rank after it is at most `dim`. This module derives the same from the hypotheses
of the selection, for arbitrary terms in an arbitrary context:

* `rate_of_first_step`: `2 · dimR ≤ 5 · dim` from `1 ≤ K`, `rankSequence ρ K dim x`,
  `spreadDecay ρ K E dim dimR x` and the start condition `(E + 1) · ρ(0) < E · dim` (the rank
  fraction is not reached before the first step).
* `start_of_zero`: the start condition from `ρ(0) = 0`, `1 ≤ E`, `1 ≤ dim`.
* `selected_family_of_first_step`: `SpreadDecayLogCount.selected_family_of_log` with the rate guard
  replaced by the rank sequence and the spread inequality of the first step alone
  (`rankSequence ρ 1 dim x`, `spreadDecay ρ 1 E dim dimR x`) and the start condition.

Proof of `rate_of_first_step`. The spread inequality at `k = 0` and `ρ(1) ≤ dim` give
`(5 dim - 2 dimR) (dim - ρ(0)) ≥ 0`, and the start condition gives
`E (dim - ρ(0)) = (E dim - (E + 1) ρ(0) - 1) + ρ(0) + 1 ≥ 1`. If `5 dim < 2 dimR`, the product of the
two is at most `- 1`.

The hypotheses of the first step are stated at one step, not at `stepCount`: `1 ≤ stepCount` is
`dimR · logDen ≤ 3 · dim · logB`, which is not known before the rate guard.

Not proved here: `rankSequence`, `spreadDecay`, the start condition and `logEnough` are hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogRate

open_ipra
open SpreadDecayLogCount (logEnough selected_family_of_log)
open SpreadSelectionCount (spreadDecay stepCount)
open SpreadSelectionDecay (rankSequence spreadGain)
open SpreadSelectionFamily (selection)
open TerminalLongFormBudget (rankFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The rate guard from the first greedy step.** -/
theorem rate_of_first_step (ρ : PTm 2) (K E dim dimR x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ K E dim dimR x)
    (start : Γ ⊢[PRAAx] lt ((E + one) * inst2 ρ zero x) (E * dim)) :
    Γ ⊢[PRAAx] le (two * dimR) (num 5 * dim) := by
  -- The rank after the first step is at most `dim`.
  have atOne : Γ ⊢[PRAAx] (le one K ⟶ le (inst2 ρ one x) dim) ⋏
      (lt one K ⟶ le (inst2 ρ one x) (inst2 ρ (succ one) x)) := by
    simpa only [Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, subst_inst2, PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE one seq
  have bounded : Γ ⊢[PRAAx] le (inst2 ρ one x) dim := atOne.andE₁.impE hK
  -- The spread inequality of the first step.
  have gainAll : Γ ⊢[PRAAx] spreadGain ρ (num 5 * dim) (two * dimR) E (E + one) dim K x := spread
  have atZero : Γ ⊢[PRAAx] lt zero K ⟶
      (lt ((E + one) * inst2 ρ zero x) (E * dim) ⟶
        le (num 5 * dim * inst2 ρ zero x + two * dimR * dim)
          (num 5 * dim * inst2 ρ (succ zero) x + two * dimR * inst2 ρ zero x)) := by
    simpa only [Fm.subst_imp, subst_le, subst_lt, subst_inst2, PTm.subst_mul, PTm.subst_add,
      PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      Prf.allE zero gainAll
  have gain : Γ ⊢[PRAAx] le (num 5 * dim * inst2 ρ zero x + two * dimR * dim)
      (num 5 * dim * inst2 ρ one x + two * dimR * inst2 ρ zero x) :=
    (atZero.impE hK).impE start
  refine .orE (lt_or_le (num 5 * dim) (two * dimR)) ?_ Prf.hyp0
  let Δ : List (Fm PTm n) := lt (num 5 * dim) (two * dimR) :: Γ
  have big : Δ ⊢[PRAAx] le (succ (num 5 * dim)) (two * dimR) := Prf.hyp0
  have g : Δ ⊢[PRAAx] le (num 5 * dim * inst2 ρ zero x + two * dimR * dim)
      (num 5 * dim * inst2 ρ one x + two * dimR * inst2 ρ zero x) := gain.wk
  have b : Δ ⊢[PRAAx] le (inst2 ρ one x) dim := bounded.wk
  have st : Δ ⊢[PRAAx] le (succ ((E + one) * inst2 ρ zero x)) (E * dim) := start.wk
  have absurd : Δ ⊢[PRAAx] le one zero := by
    ipra_le 𝔞 E * sl g + 5 * 𝔞 E * 𝔞 dim * sl b
      + sl big * (sl st + 𝔞 (inst2 ρ zero x) + 1) + sl st + 𝔞 (inst2 ρ zero x)
  exact lt_zero_absurd _ absurd

/-- The start condition for a rank sequence that starts at zero. -/
theorem start_of_zero (ρ : PTm 2) (E dim x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hdim : Γ ⊢[PRAAx] le one dim)
    (empty : Γ ⊢[PRAAx] inst2 ρ zero x ≐ zero) :
    Γ ⊢[PRAAx] lt ((E + one) * inst2 ρ zero x) (E * dim) := by
  have hED : Γ ⊢[PRAAx] le one (E * dim) := Common.one_le_mul E dim hE hdim
  have strict : Γ ⊢[PRAAx] le (succ ((E + one) * inst2 ρ zero x)) (E * dim) := by
    ipra_le sl hED with -(𝔞 E + 1) * natEq empty
  exact strict

/-- **The selected family with the rate guard derived from the first step.** This is
`SpreadDecayLogCount.selected_family_of_log` with the rate guard replaced by the rank sequence and
the spread inequality of one step and the start condition. -/
theorem selected_family_of_first_step (ρ : PTm 2) (N level dim dimR logB logDen x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le one level)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (firstSeq : Γ ⊢[PRAAx] rankSequence ρ one dim x)
    (firstSpread : Γ ⊢[PRAAx] spreadDecay ρ one (rankFactor N level) dim dimR x)
    (start : Γ ⊢[PRAAx] lt ((rankFactor N level + one) * inst2 ρ zero x)
      (rankFactor N level * dim))
    (seq : Γ ⊢[PRAAx] rankSequence ρ (stepCount dim dimR logB logDen) dim x)
    (spread : Γ ⊢[PRAAx]
      spreadDecay ρ (stepCount dim dimR logB logDen) (rankFactor N level) dim dimR x)
    (log : Γ ⊢[PRAAx] logEnough (rankFactor N level) logB logDen) :
    Γ ⊢[PRAAx] selection N level dim dimR logB logDen
      (inst2 ρ (stepCount dim dimR logB logDen) x) (stepCount dim dimR logB logDen) :=
  selected_family_of_log ρ N level dim dimR logB logDen x hN hLevel hdim hR hD
    (rate_of_first_step ρ one (rankFactor N level) dim dimR x (le_refl one) firstSeq firstSpread
      start)
    seq spread log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogRate
