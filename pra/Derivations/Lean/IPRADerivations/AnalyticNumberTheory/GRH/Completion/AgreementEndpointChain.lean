import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinChain

/-!
# The agreement form of the continuation chain for a weight read through positivity

The reference proof (`Lib/Analytic/Landau.lean`, `IsPolar.landau`) first proves that the transform
`F` EQUALS its continuation `Ψ` to the right of the abscissa (`Ψ_eq`, by
`eventuallyEq_of_eq_far_right`), and only then tests a pole. The finite endpoints
`NodeSourceChain.pos_observed_pole_contradiction` and the layers of `NodeJoinChain` above it fuse the
two steps: they conclude an arbitrary formula from a pole test (`hc`, `witness`). This module states
the first step alone, for the same layers.

Notation of `NodeSourceChain` and `NodeJoinChain`: a weight program `f`, the arguments of a kernel
grid `gk`, the window, degree and germ programs `Nw`, `Dg`, `G` in the variables
`(stage, demand, datum)`, the backward schedule of a demand function `D` (`k_T = P`,
`k_t = D(t, k_{t+1}, x)`). The window polynomial of the stage `T` is
`W_T = buffer f (argumentBody gk) (Dg(T,P,x)) (Nw(T,P,x)) (T,x)` and the germ is `G(T,P,x)`.

* `pos_observed_agreement`: the hypotheses of `pos_observed_pole_contradiction` without the pole
  test give `innerAgreement W_T (G(T,P,x)) (P ∸ (d+1))`, `d = Dg(T,P,x)`:
  `|W_T(u/8) − G(T,P,x)(u/8)| ≤ 2^-(P ∸ (d+1))` for `|u| ≤ 1`. The proof is that of
  `pos_observed_pole_contradiction` with its last step (`witness_contradiction`) removed:
  `pos_observed_iteration`, then `FinitePolePilotTransfer.disk_of_coefficients`.
* `pos_observed_wide_agreement`, `pos_slack_observed_agreement`, `pos_taylor_observed_agreement`:
  the same for the three layers of `NodeJoinChain` (concrete schedule; moment caps; constant cap and
  Taylor slack). Each proof is the proof of the contradiction form with the layer below replaced by
  its agreement form.

Hypotheses dropped with the pole test, because only `witness_contradiction` reads them: the phases
(`hc`), the lower bound (`witness`), the positivity of the weights and of the arguments on the window
of the stage `T` (`positive`/`positiveT`), and the canonical coefficients and the cap on `|ζ| ≤ 4`
of the germ of the stage `T` (`hcan`, `germ`, with the bound `B`). The length `hC` of the germ of
the stage `T` and the payment (`hpay`, `hP`, `final`) stay: `disk_of_coefficients` reads them.

Not proved here: the displayed hypotheses of each theorem (those of the contradiction forms, minus
the ones listed above); nothing else is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointChain

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRealArithmetic (positiveTerms)
open ActualLaplaceIteration (five_payment)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (capProgram tail demand degreeProgram final_payment)
open ActualScheduleWindow (windowProgram gridGuards)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTransfer (coefficients_of_disk disk_of_coefficients)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody sourceReady)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open WideCapOverlap (chartRecentring truncationGuard)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt constant_cap_at lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleGuard (slack_truncation_on_schedule)
open MomentCapsPole (capRoom subst_capRoom)
open NodeSourceChain (posObservedInputs pos_observed_iteration)
open NodeJoinChain (stagePositive pos_wide_stage_body pos_stage_recentring)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The pilot -/

/-- **The agreement at the last stage, for a weight read through positivity only.** The iteration
`NodeSourceChain.pos_observed_iteration` gives the coefficient table of the window of the stage `T`
against the germ of the stage `T` at the precision `P`; with the length of the germ and
`5(d+1) ≤ P` it is the agreement `2^-(P ∸ (d+1))` on the inner disk `|ζ| ≤ 1/8`. -/
theorem pos_observed_agreement (f : PTm 2) (gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T P x : PTm n)
    (inputs : Γ ⊢[PRAAx] posObservedInputs f gk Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 Dg T P x) (inst3 Nw T P x) (pairT T x))
      (inst3 G T P x) (monus P (succ (inst3 Dg T P x))) :=
  disk_of_coefficients f (argumentBody gk) (inst3 Nw T P x) (inst3 Dg T P x) (pairT T x) (inst3 G T P x) P hC
    (five_payment (succ (inst3 Dg T P x)) P hpay).andE₁
    (pos_observed_iteration f gk Nw Dg G Bc D T P x inputs
      (coefficients_of_disk _ _ _ _ _ _ _ hC₀ initial))

/-! ### The concrete schedule -/

/-- **The agreement at the last stage on the concrete schedule**
(`NodeJoinChain.pos_observed_wide_pole_contradiction` without the pole test). -/
theorem pos_observed_wide_agreement (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3)
    (T P x : PTm n)
    (positive : Γ ⊢[PRAAx] onSchedule T
      (stagePositive f gk (windowProgram gk cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x)))
    (truncation : Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst2 cap (var 0) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (recentring : Γ ⊢[PRAAx] onSchedule T
      (stageObservation f (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring f (argumentBody gk)
          (inst3 (windowProgram gk cap) (succ (var 0))
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x))
          (inst3 degreeProgram (succ (var 0))
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram gk cap) zero (horizon (demand cap extra) T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hP : Γ ⊢[PRAAx] le (num 5) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 degreeProgram T P x) (inst3 (windowProgram gk cap) T P x) (pairT T x))
      (inst3 G T P x) (monus P (succ (inst3 degreeProgram T P x))) := by
  refine pos_observed_agreement f gk (windowProgram gk cap) degreeProgram G (capProgram cap)
    (demand cap extra) T P x ?_ hC₀ initial hC (final_payment T P x hP)
  unfold posObservedInputs
  exact .allI (.impI (.impI (pos_wide_stage_body f gk cap extra G (var 0) _ (Syn.shift x)
    (positive.allOpen.wk.wk.impE Prf.hyp1) (ready.allOpen.wk.wk.impE Prf.hyp1)
    (germs.allOpen.wk.wk.impE Prf.hyp1) (guards.allOpen.wk.wk.impE Prf.hyp1)
    (truncation.allOpen.wk.wk.impE Prf.hyp1) ((recentring.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0) Prf.hyp0)))

/-! ### The moment caps -/

/-- **The agreement at the last stage on the slack schedule**, with the moment caps derived and the
per-node kernel recentring under the observation
(`NodeJoinChain.pos_slack_observed_pole_contradiction` without the pole test). -/
theorem pos_slack_observed_agreement (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3)
    (T P x L : PTm n)
    (positive : Γ ⊢[PRAAx] onSchedule T
      (stagePositive f gk (windowProgram gk cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk (num 32*tail cap (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (truncation : Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst2 cap (var 0) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation f (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring f (argumentBody gk)
          (inst3 (windowProgram gk cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (succ ((horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift L)))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody gk)
        (inst3 (windowProgram gk cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (room : Γ ⊢[PRAAx] onSchedule T (le (succ (inst2 cap (var 0) (Syn.shift x))) (unit (Syn.shift L))))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk)
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram gk cap) zero (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x)
      (horizon (demand cap extra) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hP : Γ ⊢[PRAAx] le (num 5) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 degreeProgram T P x) (inst3 (windowProgram gk cap) T P x) (pairT T x))
      (inst3 G T P x) (monus P (succ (inst3 degreeProgram T P x))) := by
  refine pos_observed_wide_agreement f gk cap extra G T P x positive ready germs guards
    truncation ?_ hC₀ initial hC hP
  unfold onSchedule
  exact .allI (.impI (.impI (pos_stage_recentring f gk cap extra G (var 0) _ (Syn.shift x) (Syn.shift L)
    (positive.allOpen.wk.wk.impE Prf.hyp1) (germs.allOpen.wk.wk.impE Prf.hyp1)
    (room.allOpen.wk.wk.impE Prf.hyp1) Prf.hyp0 (agree.allOpen.wk.wk.impE Prf.hyp1)
    ((nodes.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0))))

/-- **The agreement at the last stage on the schedule with the constant cap `c(x)` and the Taylor
slack** (`NodeJoinChain.pos_taylor_observed_pole_contradiction` without the pole test). -/
theorem pos_taylor_observed_agreement (f : PTm 2) (gk : Grid) (c ℓ : PTm 1) (G : PTm 3)
    (T P x : PTm n)
    (positive : Γ ⊢[PRAAx] onSchedule T
      (stagePositive f gk (windowProgram gk (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation f (argumentBody gk) (windowProgram gk (constantCap c)) degreeProgram G (var 0)
          (ap3 (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring f (argumentBody gk)
          (inst3 (windowProgram gk (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody gk)
        (inst3 (windowProgram gk (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (room : Γ ⊢[PRAAx] capRoom c ℓ x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
        (inst3 (windowProgram gk (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset gk ℓ x)) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 degreeProgram T P x)
        (inst3 (windowProgram gk (constantCap c)) T P x) (pairT T x))
      (inst3 G T P x) (monus P (succ (inst3 degreeProgram T P x))) := by
  refine pos_slack_observed_agreement f gk (constantCap c) (taylorSlack (constantCap c) gk ℓ) G T P x
    (capAt ℓ x) positive ready germs guards (slack_truncation_on_schedule c gk ℓ T P x final) nodes agree ?_ hC₀
    initial hC
    (le_trans (by ipra_le 255+20*𝔞 (lengthSum (capAt c x))+5*𝔞 (slackOffset gk ℓ x)) final)
  unfold onSchedule
  ipra_enter [hlt] with [room] using [subst_capRoom]
  rw [constant_cap_at]
  exact room

#print axioms pos_observed_agreement
#print axioms pos_observed_wide_agreement
#print axioms pos_slack_observed_agreement
#print axioms pos_taylor_observed_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointChain
