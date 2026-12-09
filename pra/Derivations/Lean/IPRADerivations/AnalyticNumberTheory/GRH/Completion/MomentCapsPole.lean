import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MomentCapsStage

/-!
# The finite pole argument on the slack schedule without the moment caps

`SlackSchedulePole.slack_node_pole_contradiction` and `taylor_node_pole_contradiction` take the
moment caps `c_j(M_(t+1),(t,x)) ≤ 2^L` for `j ≤ d'_t` (`KernelNodesReduction.momentCaps`) as a
hypothesis `caps` on the schedule. Here they are derived inside the step of the iteration, where the
observation of the stage `t` (its coefficient table) is available: `MomentCapsStage.stage_moment_caps`
gives them from `WideCapCoefficients.high_caps` and the room `cap(t,x)+1 ≤ 2^L`. Accordingly the
per-node input of every stage is required only under the observation of that stage.

Notation: `D` the demand program, `k_t = horizon D T P (t+1) x`, `p_t = D(t,k_t,x)`, `M_(t+1)` the
window of the stage `t+1` at `k_t`, `d_t` the degree of the stage `t` at `p_t`, `d'_t` that of the
stage `t+1` at `k_t`, `Obs_t` the observation of the stage `t` at `p_t`
(`FinitePolePilotIteration.stageObservation`: `|c_j(N_t,(t,x)) - γ_j(C_t)| ≤ 8^j/2^(p_t)` for
`j ≤ d_t`). The remaining node input is, at every stage `t < T`,

  `Obs_t ⟶ nodeKernelRecentring w a M_(t+1) d_t d'_t (t,x) (t+1,x) ((k_t+3) + (d'_t+1) + L)`,

i.e. under the observation of the stage `t`: for every `j ≤ d'_t` and every node `i < M_(t+1)`,
`|w_i(t+1,x) - w_i(t,x) E_(d_t+1-j)(a_i(t,x)/2)| ≤ w_i(t,x)/2^((k_t+3)+(d'_t+1)+L)`.

Proved here, as object derivations for free terms:

* `slack_observed_pole_contradiction`: for an arbitrary cap program `cap` and slack program
  `extra`, the contradiction from `density`, `germs` (wide), `guards`, `truncation`, the node input
  above, `agree`, the room `cap(t,x)+1 ≤ 2^L` at every stage, the data at the stages `0` and `T`,
  `5 ≤ P` and the pole test. Compared with `slack_node_pole_contradiction`, `caps` is replaced by
  the room, and `nodes` holds only under the observation;
* `taylor_observed_pole_contradiction`: the same for the constant cap `c(x)`, the slack
  `taylorSlack (constantCap c) g ℓ` and `L = ℓ(x)`, with the truncation guard and `5 ≤ P` derived
  from `final` (as in `taylor_node_pole_contradiction`) and the room reduced to the single
  inequality `capRoom c ℓ x`: `c(x)+1 ≤ 2^ℓ(x)`.

Not proved here (the complete list of hypotheses): of `slack_observed_pole_contradiction`,
`density`, `germs`, `guards`, `truncation`, `nodes` (under the observation), `agree`, `room`, `hC₀`,
`initial`, `hs`, `hn`, `hC`, `hcan`, `germ`, `hP`, `hc`, `witness`; of
`taylor_observed_pole_contradiction` the same with `truncation`, `hP` replaced by `final` and `room`
by `capRoom c ℓ x` (which `MomentCapsSchedule.cap_length_room` proves for `ℓ = binaryLength (c+1)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MomentCapsPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapOverlap (truncationGuard chartRecentring)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt subst_capAt constant_cap_at lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleGuard (slack_truncation_on_schedule)
open MomentCapsStage (stage_recentring observed_wide_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The room of the moment caps for the constant cap: `c(x)+1 ≤ 2^ℓ(x)`. -/
def capRoom (c ℓ : PTm 1) (x : PTm n) : Fm PTm n := le (succ (capAt c x)) (unit (capAt ℓ x))
ipra_subst capRoom [subst_capAt,subst_unit]

/-- The finite pole argument on the slack schedule for arbitrary cap and slack programs, with the
moment caps derived inside the step from the room `cap(t,x)+1 ≤ 2^L`, and the per-node kernel
recentring of every stage required only under the observation of that stage. -/
theorem slack_observed_pole_contradiction (g : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B L : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g (num 32*tail cap (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (truncation : Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst2 cap (var 0) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring (weightBody g) (argumentBody g)
          (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (succ ((horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift L)))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody g)
        (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (room : Γ ⊢[PRAAx] onSchedule T (le (succ (inst2 cap (var 0) (Syn.shift x))) (unit (Syn.shift L))))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g)
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram g cap) zero (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x)
      (horizon (demand cap extra) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 (windowProgram g cap) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram g cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 (windowProgram g cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have recentring : Γ ⊢[PRAAx] onSchedule T
      (stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring (weightBody g) (argumentBody g)
          (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))) := by
    refine .allI (.impI (.impI ?_))
    exact stage_recentring g cap extra G (var 0) _ (Syn.shift x) (Syn.shift L)
      (density.allOpen.wk.wk.impE Prf.hyp1) (germs.allOpen.wk.wk.impE Prf.hyp1)
      (room.allOpen.wk.wk.impE Prf.hyp1) Prf.hyp0 (agree.allOpen.wk.wk.impE Prf.hyp1)
      ((nodes.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)
  exact observed_wide_pole_contradiction g phase cap extra G T P x B φ density germs guards truncation recentring
    hC₀ initial hs hn hC hcan germ hP hc witness

/-- The finite pole argument on the schedule with the constant cap `c(x)` and the Taylor slack
`taylorSlack (constantCap c) g ℓ`, at the precision `s_t + ℓ(x)`, with the moment caps derived from
the room `c(x)+1 ≤ 2^ℓ(x)` and the per-node kernel recentring required only under the observation. -/
theorem taylor_observed_pole_contradiction (g : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation (weightBody g) (argumentBody g) (windowProgram g (constantCap c)) degreeProgram G (var 0)
          (ap3 (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring (weightBody g) (argumentBody g)
          (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (room : Γ ⊢[PRAAx] capRoom c ℓ x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P zero x) x)
        (inst3 (windowProgram g (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 (windowProgram g (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset g ℓ x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram g (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 (windowProgram g (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have hP : Γ ⊢[PRAAx] le (num 5) P :=
    le_trans (by ipra_le 255+20*𝔞 (lengthSum (capAt c x))+5*𝔞 (slackOffset g ℓ x)) final
  have rooms : Γ ⊢[PRAAx] onSchedule T
      (le (succ (inst2 (constantCap c) (var 0) (Syn.shift x))) (unit (Syn.shift (capAt ℓ x)))) := by
    refine .allI (.impI ?_)
    have r : Γ.map Fm.shift ⊢[PRAAx] capRoom c ℓ (Syn.shift x) := by
      simpa only [Fm.shift,subst_capRoom,Syn.shift] using room.shift
    have e : Syn.shift (capAt ℓ x) = capAt ℓ (Syn.shift x) := subst_capAt _ ℓ x
    rw [constant_cap_at,e]
    exact r.wk
  exact slack_observed_pole_contradiction g phase (constantCap c) (taylorSlack (constantCap c) g ℓ) G T P x B
    (capAt ℓ x) φ density germs guards (slack_truncation_on_schedule c g ℓ T P x final) nodes agree rooms hC₀
    initial hs hn hC hcan germ hP hc witness

#print axioms slack_observed_pole_contradiction
#print axioms taylor_observed_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MomentCapsPole
