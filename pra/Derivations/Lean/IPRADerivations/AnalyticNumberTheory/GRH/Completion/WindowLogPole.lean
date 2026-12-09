import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpPole

/-!
# The stage family with the node input replaced by clock guards

`KernelExpPole.representative_stage_pole_contradiction` is the pole contradiction of the stage
family `stageGrid g₀` whose only node input is `KernelExpLog.windowLog` (the comparison of the
exponential representative with the named-log argument at every node of the window). Here that
input is discharged: `windowLog` is derived from explicit arithmetic guards on the clocks.

Notation as in `KernelExpPole` (`k_t` the demand of the stage `t` on the schedule, `M_(t+1)` the
window, `d_t` the order, `s_t` the node precision, `R_t = taylorRadius (constantCap c) (stageGrid g₀)
t k_t x`). Proved here, as object derivations for free terms:

* `half_log_node`, `half_log`: `|a_i/2| ≤ R` (the harmonic Taylor argument,
  `NodeArgumentsHarmonic.halfBounded`) and the log guard `KernelExpLog.logGuard g₀ M R s x` give
  `|h_i| ≤ R + 1` for the named-log argument `h_i = (u₀/v₀) λ_i / 2` at every node `i < M`
  (`WindowLogNode.halfLog g₀ M (R+1) x`): the two arguments differ by at most `2^-(s+1)`
  (`PrimeRemainderDyadicLaplaceLogNode.log_against_name`, `KernelExpLog.half_close`);
* `window_stage_pole_contradiction`: the pole contradiction of
  `representative_stage_pole_contradiction` with its hypothesis `nodes` replaced by the guard family
  `windowGuards`: for every stage `t < T`, with `U_t = R_t + 1` and a fixed bound `K` of the base
  datum,

    `nodeGuard g₀ t U_t K (s_t+1) d_t x`  (`u₀, v₀, w₀ ≥ 1`, `J_(t+1) + u₀w₀ ≤ K u₀w₀`,
                                          `16(U_t+1) + (s_t+5) + 1 ≤ d_t + 1`),
    `logClockGuard g₀ U_t (s_t+1) x`      (`3^(U_t+1) · 7u₀ · 2^(s_t+5) ≤ 2^(p∸v) v₀`),
    `kernelGuard g₀ U_t K (s_t+1) x`      (`3^(U_t+1) · 7u₀ · 2^(s_t+5) ≤ 2^q v₀`, `s_t+5 ≤ q`,
                                          `8(B'+1) ≤ 2^q`, `2(B+1) · 2^(s_t+3) · 2B' ≤ 2^q`,
                                          `B = 1 + 3^(U_t+1)(U_t+1)`,
                                          `B' = 1 + 3^(K(U_t+1)) (K(U_t+1))`).

  The node input of each stage is `WindowLogNode.window_log` applied to `half_log` (fed by the
  density inputs, the grid guards and the offset guard of the stage, as in
  `KernelExpPole.stage_exp_of_log`) and the three guards.

Not proved here (the complete list of hypotheses of `window_stage_pole_contradiction`): those of
`representative_stage_pole_contradiction` other than `nodes` (on the schedule `density`, `germs`,
`guards`, `logGuards`; `offset`, `saturation`, `hC₀`, `initial`, `hs`, `hn`, `hC`, `hcan`, `germ`,
`final`, `hc`, `witness`), and the guard family `windowGuards` above. The guards are arithmetic
inequalities between the kernel clock `q`, the log clock `p ∸ v`, the shift `u₀/v₀`, the kernel
denominator `w₀`, the order `d_t`, the precision `s_t`, the Taylor radius `R_t`, the numerator
`J_(t+1) = j₀·2v₀ ∸ (t+1)u₀w₀` and the bound `K`; `K` bounds `(J_(t+1) + u₀w₀)/(u₀w₀) ≤ K` (any `K`
with `j₀·2v₀ ≤ (K-1) u₀w₀` works on the whole schedule). In particular the kernel clock must exceed
`(s_t + 5) + K(R_t + 2) log₂ 3 + O(log)`, which is the size of `log₂(1/κ)` at the smallest kernel
`κ(J_t)` of the schedule.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open GaussianExponentialAddition (unit_near_bound)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale argument argumentBody argument_body_at
  sourceReady nearRows weightBody)
open PrimeRemainderDyadicLaplaceLogNode (logPoint log_against_name)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength)
open NodeArgumentsHarmonic (offsetRoom subst_offsetRoom halfBounded stage_half_bounded)
open KernelNodesTerm (halfPoint)
open KernelExpLog (logSample logGuard subst_logGuard windowLog half_close)
open KernelExpPole (half_bounded_base representative_stage_pole_contradiction)
open WindowLogNode (halfLog nodeGuard logClockGuard kernelGuard window_log)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The named-log arguments from the harmonic ones -/

/-- At one node `i < M`: `|a_i/2| ≤ R` and the log guard give `|h_i| ≤ R + 1`. -/
theorem half_log_node (g₀ : Grid) (i M R s x : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (guard : Γ ⊢[PRAAx] logGuard g₀ M R s x)
    (half : Γ ⊢[PRAAx] bounded (halfPoint (argument g₀ i x)) R one) :
    Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x))
      (logSample g₀ i x))) (R+one) one := by
  let N := nodeNum g₀ i x
  let b := nodeDen g₀ x
  let H := scalarAt g₀.source.horizon x
  let u := scalarAt g₀.shiftNumerator x
  let v := scalarAt g₀.shiftDenominator x
  let P := monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x)
  have hv : Γ ⊢[PRAAx] le one v := guard.andE₁
  have hNi : Γ ⊢[PRAAx] le N (nodeNum g₀ M x) := add_le_add_left _ (add_le_add_left _ (le_of_lt hi))
  have hH : Γ ⊢[PRAAx] le (meshScale g₀ x*(N+b)) H :=
    le_trans (mul_le_mul_left _ (add_le_add_right _ hNi)) guard.andE₂.andE₁
  have hlog := log_against_name N (scalarAt g₀.gridClock x) (scalarAt g₀.logClock x) H (le_add_right _ _) hH
  have close := half_close u v (logPoint N b (meshScale g₀ x) H) (logSample g₀ i x) (num 8) (unit P) hv
    (unit_positive _) hlog
  have hQ : Γ ⊢[PRAAx] le one (unit P*(two*v)) :=
    GaussianRationalHorner.positive_product _ _ (unit_positive _)
      (GaussianRationalHorner.positive_product _ _ Common.one_le_two hv)
  have hU : Γ ⊢[PRAAx] le one (unit (succ s)) := unit_positive _
  have p3 : Γ ⊢[PRAAx] le one (pw (num 3) (R+one)) := pw_one_le (by ipra_le 2) _
  have grow : Γ ⊢[PRAAx] le (num 8*(one*u)*unit (succ s)) (pw (num 3) (R+one)*(num 8*(one*u))*unit (succ s)) :=
    le_congr (one_mul _) (by ipra_ring) (mul_le_mul_right (num 8*(one*u)*unit (succ s)) p3)
  have r1 : Γ ⊢[PRAAx] le (num 8*(one*u)*unit (succ s)) (one*(unit P*(two*v))) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans grow guard.andE₂.andE₂)
  have d1 := bounded_radius_mono _ _ _ _ _ hQ hU r1 (distance_symmetric _ _ _ _ hQ close)
  exact unit_near_bound _ _ R (succ s) (qmul_canonical _ _) half d1

/-- `|a_i/2| ≤ R` at every node `i < M` and the log guard give `halfLog g₀ M (R+1) x`. -/
theorem half_log (g₀ : Grid) (M R s x : PTm n)
    (half : Γ ⊢[PRAAx] halfBounded (argumentBody g₀) M x R)
    (guard : Γ ⊢[PRAAx] logGuard g₀ M R s x) :
    Γ ⊢[PRAAx] halfLog g₀ M (R+one) x := by
  have guard' : Γ.map Fm.shift ⊢[PRAAx] logGuard g₀ (Syn.shift M) (Syn.shift R) (Syn.shift s) (Syn.shift x) := by
    simpa only [Fm.shift,subst_logGuard,Syn.shift] using guard.shift
  unfold halfLog
  refine .allI (.impI ?_)
  have half' := half.allOpen.wk.impE Prf.hyp0
  rw [argument_body_at] at half'
  have out := half_log_node g₀ (var 0) (Syn.shift M) (Syn.shift R) (Syn.shift s) (Syn.shift x) Prf.hyp0 guard'.wk half'
  simpa only [Syn.shift,LeanProofs.IPRA.PTm.subst_add,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using out

/-! ### One stage -/

/-- The node input `windowLog` of one stage from its density inputs, grid guards, the offset guard,
the log guard and the three window guards. -/
theorem stage_window_log (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (t k x A d s T : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) cap) (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g₀) A t x)
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (guard : Γ ⊢[PRAAx] logGuard g₀ (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x)
      (taylorRadius cap (stageGrid g₀) t k x) s x)
    (win : Γ ⊢[PRAAx] nodeGuard g₀ t (taylorRadius cap (stageGrid g₀) t k x+one) T s d x ⋏
      logClockGuard g₀ (taylorRadius cap (stageGrid g₀) t k x+one) s x ⋏
      kernelGuard g₀ (taylorRadius cap (stageGrid g₀) t k x+one) T s x) :
    Γ ⊢[PRAAx] windowLog g₀ (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x) t d s x := by
  have half := stage_half_bounded g₀ cap t k x density.andE₁ guards.andE₂.andE₁ offset
  have half₀ := half_bounded_base g₀ _ t x _ half
  exact window_log g₀ _ t d s x _ T (half_log g₀ _ _ s x half₀ guard) win.andE₁ win.andE₂.andE₁ win.andE₂.andE₂

/-! ### The restated pole contradiction -/

/-- `representative_stage_pole_contradiction` with the node input `windowLog` derived from the
guard family `windowGuards` (and the hypotheses already present). -/
theorem window_stage_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B K : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (windowGuards : Γ ⊢[PRAAx] onSchedule T
      (nodeGuard g₀ (var 0)
          (taylorRadius (constantCap c) (stageGrid g₀) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)+one)
          (Syn.shift K)
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x)))
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⋏
        logClockGuard g₀
          (taylorRadius (constantCap c) (stageGrid g₀) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)+one)
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x)))
          (Syn.shift x) ⋏
        kernelGuard g₀
          (taylorRadius (constantCap c) (stageGrid g₀) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)+one)
          (Syn.shift K)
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
  refine representative_stage_pole_contradiction g₀ phase c G T P x B φ density germs guards ?_ logGuards offset
    saturation hC₀ initial hs hn hC hcan germ final hc witness
  refine .allI (.impI (.impI (.impI ?_)))
  exact stage_window_log g₀ (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) (var 0) _
    (Syn.shift x) _ _ _ (Syn.shift K)
    (density.allOpen.wk.wk.wk.impE Prf.hyp2) (guards.allOpen.wk.wk.wk.impE Prf.hyp2) offset'.wk.wk.wk
    (logGuards.allOpen.wk.wk.wk.impE Prf.hyp2) (windowGuards.allOpen.wk.wk.wk.impE Prf.hyp2)

#print axioms half_log
#print axioms stage_window_log
#print axioms window_stage_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogPole
