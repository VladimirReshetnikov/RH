import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpCombined
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpLog

/-!
# The stage family with the comparison of the exponential representative as the node input

`KernelExpCombined.exp_stage_pole_contradiction` is the pole contradiction of the stage family
`stageGrid g₀` without the moment caps, with the node input `nodeKernelExp` (the comparison of the
weights `w_i(t+1)` and `w_i(t) E_(d+1)(a_i/2)`). Here that input is discharged down to the
comparison of the exponential representative.

Notation as in `KernelExpCombined` (`D`, `k_t`, `p_t`, `M_(t+1)`, `d_t`, `d'_t`,
`s_t = nodePrecision (capLength c) k_t d'_t x`), and `R_t = taylorRadius (constantCap c)
(stageGrid g₀) t k_t x = 32τ + k_t + 2⌈u₀/v₀⌉` (`SlackScheduleProgram.taylorRadius`). At the base datum
`x`: `N_i = b + o + i`, `κ(J) = sample(q, N_i, b, J, w₀·2v₀)`, `J_(t+1) = j₀·2v₀ ∸ (t+1)·u₀w₀`,
`c = u₀w₀`, `λ_i` the sample of the named logarithm of `N_i/b` at the clock `p ∸ v`
(`KernelExpLog.logSample`).

Proved here, as object derivations for free terms:

* `half_bounded_base`: `|a_i/2| ≤ R` for the stage family at `(t,x)` is the same bound for the base
  grid at `x` (the Taylor argument does not read the stage);
* `stage_exp_of_log`: at one stage `t` and demand `k`, for any order `d` and precision `s`,
  `nodeKernelExp w a M_(t+1) (d+1) (t,x) (t+1,x) (s+1)` from the density inputs and the grid guards
  of the stage `t`, the offset guard, the non-saturation of the kernel, the log guard
  `KernelExpLog.logGuard g₀ M_(t+1) R (s+1) x` and `KernelExpLog.windowLog g₀ M_(t+1) t d (s+1) x`.
  The chain is `NodeArgumentsHarmonic.stage_half_bounded` (`|a_i/2| ≤ R`),
  `KernelExpLog.window_shift_of_log` (harmonic argument from the named-log argument) and
  `KernelExpWeights.stage_kernel_exp` (weights from kernels);
* `representative_stage_pole_contradiction`: the pole contradiction of
  `exp_stage_pole_contradiction` with its node input replaced by: for every `t < T`,

    `kernelUnsaturated g₀ t x ⟶ stageObservation w a (windowProgram …) degreeProgram G t p_t x ⟶
       windowLog g₀ M_(t+1) t d_t (s_t+1) x`,

  i.e. for every node `i < M_(t+1)`:
  `|κ(J_(t+1)) - κ(J_(t+1)+c) E_(d_t+1)((u₀/v₀)λ_i/2)| ≤ κ(J_(t+1)+c) / 2^(s_t+2)`, and the guard
  on the schedule `logGuard g₀ M_(t+1) R_t (s_t+1) x`: `1 ≤ v₀`, `m (N_(M_(t+1)) + b) ≤ H`,
  `3^(R_t+1) · 8u₀ · 2^(s_t+2) ≤ 2^(p∸v) · 2v₀`.

Not proved here (the complete list of hypotheses of `representative_stage_pole_contradiction`): on
the schedule, `density`, `germs`, `guards`, `nodes` (the comparison of the representative above,
under the non-saturation and the observation of its stage), `logGuards`; the guards `offset`
(`o₀ ≤ b₀`) and `saturation` (`T·u₀w₀ ≤ j₀·2v₀`); `hC₀`, `initial` at the stage zero; `hs`, `hn`,
`hC`, `hcan`, `germ` at the stage `T`; the lower bound `final` on `P`; the pole test `hc`,
`witness`. The comparison of the representative is the statement that lowering the kernel exponent
by `u₀/(2v₀)` multiplies the sampled kernel by `(N_i/b)^(u₀/(2v₀)) = e^((u₀/v₀) ln(N_i/b)/2)`; it
contains the sampling error of `sample` at the kernel clock `q`, the sampling error of `λ_i` and
the truncation error of `E_(d_t+1)`, all relative to `κ(J_(t+1)+c)`. The log guard bounds the
demands `k_t` (through `R_t` and `s_t`) by the log clock of the base grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody argument_body_at nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards window_guard)
open ActualScheduleFamily (stageGrid)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open KernelNodesStage (stage_argument)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength)
open NodeArgumentsHarmonic (offsetRoom subst_offsetRoom halfBounded stage_half_bounded)
open NodeArgumentsReduction (nodeKernelExp near_rows_mono)
open KernelExpWeights (stage_kernel_exp)
open KernelExpLog (logGuard windowLog window_shift_of_log)
open KernelExpCombined (exp_stage_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The half Taylor arguments of the stage family at `(t,x)` are those of the base grid at `x`. -/
theorem half_bounded_base (g₀ : Grid) (M t x R : PTm n)
    (h : Γ ⊢[PRAAx] halfBounded (argumentBody (stageGrid g₀)) M (pairT t x) R) :
    Γ ⊢[PRAAx] halfBounded (argumentBody g₀) M x R := by
  have e : Syn.shift (pairT t x) = pairT (Syn.shift t) (Syn.shift x) := by simp [Syn.shift]
  unfold halfBounded
  refine .allI (.impI ?_)
  have h' := h.allOpen.wk.impE Prf.hyp0
  rw [e] at h'
  have arg : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 (argumentBody (stageGrid g₀)) (var 0) (pairT (Syn.shift t) (Syn.shift x)) ≐
        inst2 (argumentBody g₀) (var 0) (Syn.shift x) := by
    have e2 := congrInst2 (Γ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) (argumentBody g₀) (.eqRefl (var 0))
      (snd_pair (Syn.shift t) (Syn.shift x))
    rw [argument_body_at,argument_body_at,stage_argument]
    simpa only [argument_body_at] using e2
  exact bound_congr (qmul_congr (.eqRefl _) arg) (.eqRefl _) (.eqRefl _) h'

/-- One stage: the weight comparison with the long truncation from the comparison of the
representative with the named-log argument. -/
theorem stage_exp_of_log (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (t k x A d s : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) cap) (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g₀) A t x)
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (room : Γ ⊢[PRAAx] kernelUnsaturated g₀ t x)
    (guard : Γ ⊢[PRAAx] logGuard g₀ (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x)
      (taylorRadius cap (stageGrid g₀) t k x) (succ s) x)
    (log : Γ ⊢[PRAAx] windowLog g₀ (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x) t d (succ s) x) :
    Γ ⊢[PRAAx] nodeKernelExp (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
      (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x) (succ d) (pairT t x) (pairT (succ t) x) (succ s) := by
  let g := stageGrid g₀
  let M := inst3 (windowProgram g cap) (succ t) k x
  let N := inst3 (windowProgram g cap) t (ap3 (demand cap extra) t k x) x
  have hs : Γ ⊢[PRAAx] sourceReady g (pairT t x) := density.andE₁
  have hn : Γ ⊢[PRAAx] nearRows g N (pairT t x) := density.andE₂
  have hn' : Γ ⊢[PRAAx] nearRows g M (pairT t x) := near_rows_mono g M N (pairT t x) (window_guard g cap extra t k x) hn
  have half := stage_half_bounded g₀ cap t k x hs guards.andE₂.andE₁ offset
  have half₀ := half_bounded_base g₀ M t x _ half
  have shift := window_shift_of_log g₀ M t d (succ s) _ x half₀ guard log
  exact stage_kernel_exp g₀ M t (succ d) (succ s) x hs hn' room shift

/-- `exp_stage_pole_contradiction` with the node input reduced to the comparison of the exponential
representative with the named-log argument (under the non-saturation and the observation of the
stage) and the log guards on the schedule. -/
theorem representative_stage_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g₀ (var 0) (Syn.shift x) ⟶
        stageObservation (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀)) (windowProgram (stageGrid g₀) (constantCap c))
          degreeProgram G (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x) ⟶
        windowLog g₀
          (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule T
      (logGuard g₀
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (taylorRadius (constantCap c) (stageGrid g₀) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))
        (Syn.shift x)))
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g₀ T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g₀) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have offset' : Γ.map Fm.shift ⊢[PRAAx] offsetRoom g₀ (Syn.shift x) := by
    simpa only [Fm.shift,subst_offsetRoom,Syn.shift] using offset.shift
  refine exp_stage_pole_contradiction g₀ phase c G T P x B φ density germs guards ?_ offset saturation hC₀ initial
    hs hn hC hcan germ final hc witness
  refine .allI (.impI (.impI (.impI ?_)))
  exact stage_exp_of_log g₀ (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) (var 0) _
    (Syn.shift x) _ _ _
    (density.allOpen.wk.wk.wk.impE Prf.hyp2) (guards.allOpen.wk.wk.wk.impE Prf.hyp2) offset'.wk.wk.wk Prf.hyp1
    (logGuards.allOpen.wk.wk.wk.impE Prf.hyp2)
    (((nodes.allOpen.wk.wk.wk.impE Prf.hyp2).impE Prf.hyp1).impE Prf.hyp0)

#print axioms half_bounded_base
#print axioms stage_exp_of_log
#print axioms representative_stage_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpPole
