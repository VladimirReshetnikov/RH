import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesClocks

/-!
# The joined continuation with the node inputs discharged

`OneBlockJoin.one_block_contradiction` keeps, in its group (iii), the node comparison at the anchor:
`nodes` (`windowLog g'' N_(t+1) t d_t (s_t+1) x` on every stage of the schedule) and `logGuards`
(`logGuard g'' N_(t+1) R_t (s_t+1) x`), for the anchored grid `g'' = anchorGrid G₀ R₀` of the base
grid `G₀ = joinGrid g s₀ c T P`. Here both are derived, for the grid and the configuration with the
raised clocks of `OneBlockNodesClocks`:

  `g' = kernelGrid g c T P`     (kernel clock `q(g) + windowKernelClock`),
  `s' = logInputs g s₀ c T P`   (`logMin(s₀) + windowLogClock`).

## Result

`one_block_nodes_contradiction`: every formula `φ`, from the hypotheses (i), (ii), (iv), (v) of
`one_block_contradiction` for `g'`, `s'` (the determinant side, the germs, the pole test, and
`hu : 1 ≤ u(x)`, `hv : 1 ≤ v(x)`, `final : 5 (52 + 4 lengthSum(c(x)) + slackOffset) ≤ P(x)`) and one
further positivity guard on a free field of `g`:

  `hw : 1 ≤ w(x)`   (the kernel denominator of `g`).

The fields `u`, `v`, `w` of `g'` are those of `g` (the raise touches only the kernel clock), and the
hypotheses that read only the shift (`contDemand`, `nextDemand`, `firstDemand`, `final`) and the
source guards `srcF`, `srcG` are stated for `g` and `s₀`.

The proof of (iii), stage by stage (`OneBlockNodesStage.schedule_nodes`):

* `logGuards`: `1 ≤ v` is `hv`; the horizon conjunct `m'' (N + b'') ≤ H` holds outright
  (`OneBlockNodesHorizon.schedule_horizon`: `N + b'' ≤ 4 · 2^D b''`, `b'' m'' = mesh p`,
  `mesh p (S+1) ≤ H` and `4 · 2^D ≤ (2^(M_b))^3 ≤ S`); the clock conjunct from the log clock bound
  (`OneBlockNodesClocks.log_clock_paid`);
* `nodes`: `WindowLogNode.window_log` with `halfLog` from the anchored half-argument bound
  (`half_bounded_anchored`: `sourceReady G₀ x` from the near rows of (i), `clockRoom`, `anchorRoom`
  by the choice of the anchor) and the log guard, and the three window guards from
  `WindowGuardsPole.stage_window_guards` at `K = j₀·2v + 1`, with `P ≥ 45` from `final` and the two
  clock bounds `log_clock_paid`, `kernel_clock_paid`.

## Feasibility of what remains

No hypothesis of group (iii) is left. The arithmetic guards that remain are `hu`, `hv`, `hw`
(positivity of the shift `u/v` and of the kernel denominator `w` of `g`, free fields of the datum,
e.g. `u = v = w = 1`) and `final` (a lower bound on the free program `P` by programs that do not
read `P`). None of them is refutable. The raised clocks keep the construction consistent: the raises
read only `u, v, w`, `T`, `c`, `P` (not `logMin`, not the kernel clock), and the kernel numerator
`T·u·w` is unchanged, so the non-saturation `join_saturation` still holds.

Not proved here: the hypotheses (i), (ii), (iv), (v) of `one_block_contradiction` (for `g'`, `s'`)
and `hw`, all explicit arguments.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (saturatedGrid contSlack contDemand nextDemand firstDemand)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoinClock (clock_room clock_anchor_room)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinAnchored joinWindowProgram joinWeight
  joinArgument joinWindow one_block_contradiction)
open WindowGuardsPole (final_large)
open OneBlockNodesStage (schedule_nodes)
open OneBlockNodesHorizon (schedule_horizon)
open OneBlockNodesClocks (kernelGrid logInputs log_clock_paid kernel_clock_paid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The joined continuation with the node comparison discharged.** `one_block_contradiction` for
the grid `kernelGrid g c T P` and the configuration `logInputs g s₀ c T P`, without its group (iii);
the only new hypothesis is `hw : 1 ≤ w(x)`. -/
theorem one_block_nodes_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2) (G : PTm 3)
    (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid g c T P) (logInputs g s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid g c T P) T) (joinBound (kernelGrid g c T P) c T P))) M)
      (joinWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x) x)
    -- (ii) the germs
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (joinWeight (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hC : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iv) the pole test
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (joinWeight (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
          (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P))
        (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x)) :
    Γ ⊢[PRAAx] φ := by
  have inputs := one_block_inputs (saturatedGrid (kernelGrid g c T P) T) (joinInputs (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
    (joinBound (kernelGrid g c T P) c T P) M x srcF srcG unitAtNodes scalar hv
  have ready : Γ ⊢[PRAAx] sourceReady (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) x := inputs.andE₁
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack (kernelGrid g c T P) c) T P x
  have horizon := schedule_horizon (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P)
    (joinBound (kernelGrid g c T P) c T P) (constantCap c)
    (taylorSlack (constantCap c) (stageGrid (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)) (capLength c))
    (scalarAt T x) (scalarAt P x) x hF
  have both := schedule_nodes (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
    (joinAnchor (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) c (scalarAt T x) (scalarAt P x) x ready
    (clock_room (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P) (joinBound (kernelGrid g c T P) c T P) x)
    (clock_anchor_room (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P) (joinBound (kernelGrid g c T P) c T P) x)
    hu hv hw (final_large g c (scalarAt P x) x final) horizon
    (log_clock_paid g s₀ c T P x) (kernel_clock_paid g s₀ c T P x)
  exact one_block_contradiction (kernelGrid g c T P) (logInputs g s₀ c T P) M c T P phase G x B φ
    srcF srcG unitAtNodes scalar germs hC₀ initial hC hcan germ
    (.allI (.impI (.impI (.impI (both.allOpen.wk.wk.wk.impE Prf.hyp2).andE₂))))
    (.allI (.impI (both.allOpen.wk.impE Prf.hyp0).andE₁))
    hc witness hu hv final

#print axioms one_block_nodes_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesJoin
