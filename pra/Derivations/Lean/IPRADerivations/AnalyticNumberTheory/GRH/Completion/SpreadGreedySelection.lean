import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedySequence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogEnough
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogRate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalWeightBase

/-! Rank and translate count for one computed tuple at the arithmetic
weight base. The dimension loss is bounded by `f/Z`. The same tuple
is available for the short and long volumes via `labels`. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedySelection

open_ipra
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)
open SpreadGreedySequence (ranks history rows common sequence decay)
open SpreadRamifiedBudget (accuracy)
open SpreadSelectionCount (stepCount)
open SpreadSelectionFamily (selection one_le_rank_factor)
open SpreadWeightLogEnough (selected_family_at_weight_base)
open SpreadWeightLogLevel (one_le_weight_base)
open SpreadWeightLogRate (start_of_zero rate_of_first_step)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)}

def steps (M Q N v s : PTm 1) : PTm 1 :=
  stepCount v s (logNumerator M Q N) (logDenominator M N)

def labels (q : PTm 2) (M Q N v s y : PTm 1) : PTm 1 :=
  history q (steps M Q N v s) y

def conditions (q R P : PTm 2) (M Q N v d s f Z H V y : PTm 1) : Fm PTm 1 :=
  let b := weightBase Q N
  let A := accuracy b
  let E := rankFactor N b
  le one v ⋏ le one d ⋏ le s d ⋏ le one Z ⋏ le (A*f) Z ⋏ le (Z*d) (Z*s+f*d) ⋏
    le one H ⋏ le (v*V) (succ (fstT y)*d*d*A*(A+one)*H*H) ⋏
    (inst2 R zero y ≐ zero) ⋏ rows q R P (succ (steps M Q N v s)) E v d s A H V y

/-- The first translate pays the rate used to prove that the computed
number of translates suffices. No separate rank or rate premise. -/
theorem select (q R P : PTm 2) (M Q N v d s f Z H V y : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le two N) (fit : Γ ⊢[PRAAx] le Q N)
    (data : Γ ⊢[PRAAx] conditions q R P M Q N v d s f Z H V y) :
    Γ ⊢[PRAAx] selection N (weightBase Q N) v s (logNumerator M Q N) (logDenominator M N)
      (inst2 R (labels q M Q N v s y) y) (steps M Q N v s) := by
  let K := steps M Q N v s
  let E := rankFactor N (weightBase Q N)
  let A := accuracy (weightBase Q N)
  unfold conditions at data
  ipra_rcases data as ⟨hv,hd,sub,hZ,small,dim,hH,moment,start,trace⟩
  have hb := one_le_weight_base Q N hQ (le_trans Common.one_le_two hN) fit
  have hE := one_le_rank_factor N _ (le_trans Common.one_le_two hN) hb
  have hA : Γ ⊢[PRAAx] le two A := le_trans (by ipra_le!)
    (Common.mul_le_mul (mul_le_mul_left (num 8) hb) hb)
  have loss := SpreadRamifiedBudget.loss A d s f Z hZ small dim
  have hs := SpreadRamifiedBudget.positive A d s hA hd loss
  have ratio := SpreadRamifiedBudget.ratio E A d s (SpreadRamifiedBudget.room Q N hQ hN fit) loss
  have hc : Γ ⊢[PRAAx] common E v d s A H V y :=
    .andI (le_trans Common.one_le_two hA) (.andI hH (.andI sub (.andI ratio moment)))
  have seq := sequence q R P (succ K) _ E v d s A H V y (le_succ_self K) trace
  have gain := decay q R P (succ K) _ E v d s A H V y (le_succ_self K) hc trace
  have rate := rate_of_first_step (ranks q R) (succ K) E v s y (Common.one_le_succ K)
    (sequence q R P _ _ _ _ _ _ _ _ _ _ (le_refl _) trace)
    (decay q R P _ _ _ _ _ _ _ _ _ _ (le_refl _) hc trace)
    (start_of_zero _ _ _ _ hE hv (SpreadGreedySequence.empty q R y start))
  have picked := selected_family_at_weight_base (ranks q R) M Q N v s y hM hQ hN fit hv hs
    rate seq gain
  rw [SpreadGreedySequence.read] at picked
  exact picked

#print axioms select

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedySelection
