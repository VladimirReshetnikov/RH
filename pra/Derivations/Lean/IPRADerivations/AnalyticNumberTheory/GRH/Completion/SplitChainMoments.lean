import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainSchedule

/-!
# The moment caps and the slack schedule for a split quadrature

Notation of `SplitChainSchedule`: density grid `gd`, kernel grid `gk`, `w = splitWeightBody gd gk`,
`a = argumentBody gk`, windows `windowProgram gk cap`. At a stage `t` with the demand `k` of the stage
`t+1`: `p = D(t,k,x)`, `M` the window of the stage `t+1`, `d`, `d'` the degrees of the stages `t`,
`t+1`, `L` the cap exponent.

Proved here, as object derivations for free terms (the copies of `MomentCapsStage` and
`MomentCapsPole` for a pair of grids):

* `split_stage_moment_caps`: the moment caps `c_j(M,(t,x)) ≤ 2^L` (`j ≤ d'`) of the split
  quadrature from the density inputs of `gd`, the source of `gk`, the wide germ inputs, the room
  `cap(t,x)+1 ≤ 2^L` and the observation of the stage `t`;
* `split_stage_recentring`: `WideCapOverlap.chartRecentring` at the stage `t` from the same data,
  the agreement of the arguments and the per-node kernel recentring `nodeKernelRecentring` at the
  precision `(k+3) + (d'+1) + L`;
* `split_slack_observed_pole_contradiction`: the pole argument for arbitrary cap and slack programs
  with the moment caps derived and the node input under the observation;
* `split_taylor_observed_pole_contradiction`: the same for the constant cap `c(x)`, the slack
  `taylorSlack (constantCap c) gk ℓ` and `L = ℓ(x)`, with the truncation guard and `5 ≤ P` from
  `final` and the room reduced to `capRoom c ℓ x`.

Not proved here (hypotheses of `split_taylor_observed_pole_contradiction`): on the schedule,
`density` (of `gd` on the windows of `gk`), `ready` (`sourceReady gk (t,x)`), `germs`, `guards`
(`gridGuards gk`), `nodes` (the per-node kernel recentring of the split weights, under the
observation), `agree` (the arguments of `gk` at `(t,x)` and `(t+1,x)`); `room`; `hC₀`, `initial`;
`hs`, `hn` (of `gd`), `hv` (`1 ≤ v'(gk)`), `hC`, `hcan`, `germ` at the stage `T`; `final`; the pole
test `hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainMoments

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards window_guard)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTail (positive_terms_mono)
open WideCapCoefficients (high_caps disk_circle)
open WideCapOverlap (truncationGuard chartRecentring schedule_orders)
open WideCapAssembly (wideGermInputs)
open ChartRecentringHead (recentring_of_kernel)
open ChartRecentringAssembly (degree_order)
open ChartRecentringCoefficients (kernel_of_coefficients)
open ChartRecentringGuard (constantCap capAt subst_capAt constant_cap_at lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps coefficients_of_nodes)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleGuard (slack_truncation_on_schedule)
open MomentCapsStage (caps_of_high)
open MomentCapsPole (capRoom subst_capRoom)
open AnchoredChainGrid (splitWeightBody)
open SplitChainStep (split_positive)
open SplitChainSchedule (split_observed_wide_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### One stage -/

/-- The moment caps of the window of the stage `t+1` of the split quadrature at the datum `(t,x)`. -/
theorem split_stage_moment_caps (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x L : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (room : Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit L))
    (obs : Γ ⊢[PRAAx] stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] momentCaps (splitWeightBody gd gk) (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) L := by
  have positive := split_positive gd gk _ (pairT t x) density.andE₁ ready density.andE₂
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  have high := high_caps (splitWeightBody gd gk) (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x) _ _
    (pairT t x) _ (inst2 cap t x) _ (window_guard gk cap extra t k x) positive.andE₁ positive.andE₂ germs.andE₁
    germs.andE₂.andE₁ (disk_circle _ _ _ germs.andE₂.andE₂.andE₁) obs orders.andE₂.andE₂.andE₁
  exact caps_of_high _ _ _ _ _ _ _ _ high (degree_order cap extra t k x) room

/-- The recentring of the stage `t` of the split quadrature from the per-node kernel recentring. -/
theorem split_stage_recentring (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x L : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (room : Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit L))
    (obs : Γ ⊢[PRAAx] stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x)
    (agree : Γ ⊢[PRAAx] argumentsAgree (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x)
      (pairT t x) (pairT (succ t) x))
    (nodes : Γ ⊢[PRAAx] nodeKernelRecentring (splitWeightBody gd gk) (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) (succ (k+two)+succ (inst3 degreeProgram (succ t) k x)+L)) :
    Γ ⊢[PRAAx] chartRecentring (splitWeightBody gd gk) (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) k := by
  have pos := split_positive gd gk _ (pairT t x) density.andE₁ ready density.andE₂
  have hMN := window_guard (Γ := Γ) gk cap extra t k x
  exact recentring_of_kernel _ _ _ _ _ _ _ _ (degree_order cap extra t k x)
    (kernel_of_coefficients _ _ _ _ _ _ _ _
      (coefficients_of_nodes _ _ _ _ _ _ _ _ L (positive_terms_mono _ _ _ _ hMN pos.andE₁)
        (positive_terms_mono _ _ _ _ hMN pos.andE₂) agree
        (split_stage_moment_caps gd gk cap extra G t k x L density ready germs room obs) nodes))

/-! ### The schedule -/

/-- The pole argument on the slack schedule of the split quadrature, for arbitrary cap and slack
programs, with the moment caps derived and the per-node kernel recentring under the observation. -/
theorem split_slack_observed_pole_contradiction (gd gk : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B L : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs gd (windowProgram gk cap) (demand cap extra) (var 0)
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
      (stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring (splitWeightBody gd gk) (argumentBody gk)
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
      (buffer (splitWeightBody gd gk) (argumentBody gk)
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram gk cap) zero (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x)
      (horizon (demand cap extra) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady gd (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows gd (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator (pairT T x)))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (splitWeightBody gd gk) (argumentBody gk)) (inst3 (windowProgram gk cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have recentring : Γ ⊢[PRAAx] onSchedule T
      (stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring (splitWeightBody gd gk) (argumentBody gk)
          (inst3 (windowProgram gk cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))) := by
    refine .allI (.impI (.impI ?_))
    exact split_stage_recentring gd gk cap extra G (var 0) _ (Syn.shift x) (Syn.shift L)
      (density.allOpen.wk.wk.impE Prf.hyp1) (ready.allOpen.wk.wk.impE Prf.hyp1) (germs.allOpen.wk.wk.impE Prf.hyp1)
      (room.allOpen.wk.wk.impE Prf.hyp1) Prf.hyp0 (agree.allOpen.wk.wk.impE Prf.hyp1)
      ((nodes.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)
  exact split_observed_wide_pole_contradiction gd gk phase cap extra G T P x B φ density ready germs guards
    truncation recentring hC₀ initial hs hn hv hC hcan germ hP hc witness

/-- The pole argument on the schedule with the constant cap `c(x)` and the Taylor slack
`taylorSlack (constantCap c) gk ℓ` for the split quadrature. -/
theorem split_taylor_observed_pole_contradiction (gd gk : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs gd (windowProgram gk (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk (constantCap c)) degreeProgram G (var 0)
          (ap3 (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring (splitWeightBody gd gk) (argumentBody gk)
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
      (buffer (splitWeightBody gd gk) (argumentBody gk)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
        (inst3 (windowProgram gk (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady gd (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows gd (inst3 (windowProgram gk (constantCap c)) T P x) (pairT T x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator (pairT T x)))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset gk ℓ x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram gk (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (splitWeightBody gd gk) (argumentBody gk)) (inst3 (windowProgram gk (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have hP : Γ ⊢[PRAAx] le (num 5) P :=
    le_trans (by ipra_le 255+20*𝔞 (lengthSum (capAt c x))+5*𝔞 (slackOffset gk ℓ x)) final
  have rooms : Γ ⊢[PRAAx] onSchedule T
      (le (succ (inst2 (constantCap c) (var 0) (Syn.shift x))) (unit (Syn.shift (capAt ℓ x)))) := by
    refine .allI (.impI ?_)
    have r : Γ.map Fm.shift ⊢[PRAAx] capRoom c ℓ (Syn.shift x) := by
      simpa only [Fm.shift,subst_capRoom,Syn.shift] using room.shift
    have e : Syn.shift (capAt ℓ x) = capAt ℓ (Syn.shift x) := subst_capAt _ ℓ x
    rw [constant_cap_at,e]
    exact r.wk
  exact split_slack_observed_pole_contradiction gd gk phase (constantCap c) (taylorSlack (constantCap c) gk ℓ) G T P x B
    (capAt ℓ x) φ density ready germs guards (slack_truncation_on_schedule c gk ℓ T P x final) nodes agree rooms hC₀
    initial hs hn hv hC hcan germ hP hc witness

#print axioms split_stage_moment_caps
#print axioms split_stage_recentring
#print axioms split_slack_observed_pole_contradiction
#print axioms split_taylor_observed_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainMoments
