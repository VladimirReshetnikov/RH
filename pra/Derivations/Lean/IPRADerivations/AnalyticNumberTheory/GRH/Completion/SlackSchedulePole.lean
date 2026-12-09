import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesPole

/-!
# The finite pole argument from the per-node kernel recentring on the slack schedule

`KernelNodesPole.node_pole_contradiction` (through `ChartRecentringCoefficients`,
`ChartRecentringAssembly`) is stated for the schedule without slack (`noSlack`), on which the per-node
statement `nodeKernelRecentring` is false for every large demand: the truncation order
`d - d' + 1 ≈ 8 τ` of the node rows is far below the size `≈ 22 τ` of the half Taylor arguments
`a_i/2` on the window. Here the argument is restated for an arbitrary slack program, and then for the
Taylor slack `SlackScheduleProgram.taylorSlack`.

* `slack_node_pole_contradiction`: for an arbitrary cap program `cap` and slack program `extra`, the
  contradiction from the density inputs, the wide germ inputs, the grid guards, the truncation guard
  (`WideCapOverlap.truncationGuard`), the per-node kernel recentring at the precision
  `s_t + L = (k_t+3) + (d'_t+1) + L`, the agreement of the Taylor arguments and the moment caps
  `2^L` at every stage, the data at the stages `0` and `T`, `5 ≤ P` and the pole test. The proof is
  the chain `KernelNodesReduction.coefficients_of_nodes`,
  `ChartRecentringCoefficients.kernel_of_coefficients`, `ChartRecentringHead.recentring_of_kernel`
  (with `ChartRecentringAssembly.degree_order`), `WideCapAssembly.wide_pole_contradiction`, none of
  which depends on the slack.
* `taylor_node_pole_contradiction`: the same for the constant cap `c(x)`, the slack
  `taylorSlack (constantCap c) g ℓ` and `L = ℓ(x)`, with the truncation guard derived
  (`SlackScheduleGuard.slack_truncation_on_schedule`) from the single lower bound
  `5 (52 + 4 (b₃ + b₄) + 16 ⌈u₀/v₀⌉ + ℓ(x)) ≤ P` on the final demand, which also gives `5 ≤ P`.

On this schedule the remaining node statement is no longer refuted by the degree count: at every
stage the order of every node row is at least `16 R + s + 1` with `R = 32 τ + k + 2 ⌈u₀/v₀⌉ ≥` the
expected size of `|a_i/2|` (`SlackScheduleProgram.order_gap`), and for `|q| ≤ R` the truncated
exponential of that order is within `2^-s` of every longer truncation
(`SlackScheduleTail.schedule_node_tail`). What remains of `nodeKernelRecentring` is the comparison of
the next-stage kernel sample with the current one times the exponential of half the argument, and the
bound `|a_i/2| ≤ R`.

Not proved here (the complete list of hypotheses): of `slack_node_pole_contradiction`, all displayed
hypotheses (`density`, `germs`, `guards`, `truncation`, `nodes`, `agree`, `caps`, `hC₀`, `initial`,
`hs`, `hn`, `hC`, `hcan`, `germ`, `hP`, `hc`, `witness`); of `taylor_node_pole_contradiction`, the
same with `truncation` and `hP` replaced by `final`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackSchedulePole

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody positive_grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards window_guard)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTail (positive_terms_mono)
open WideCapOverlap (truncationGuard chartRecentring)
open WideCapAssembly (wideGermInputs wide_pole_contradiction)
open ChartRecentringGuard (constantCap capAt lengthSum)
open ChartRecentringHead (recentring_of_kernel)
open ChartRecentringAssembly (degree_order)
open ChartRecentringCoefficients (kernel_of_coefficients)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps coefficients_of_nodes)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleGuard (slack_truncation_on_schedule)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The finite pole argument from the per-node kernel recentring, for an arbitrary cap program and
an arbitrary slack program, with the truncation guard as a hypothesis on the schedule. -/
theorem slack_node_pole_contradiction (g : Grid) (phase cap : PTm 2) (extra G : PTm 3)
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
      (nodeKernelRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift L)))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody g)
        (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (caps : Γ ⊢[PRAAx] onSchedule T
      (momentCaps (weightBody g) (argumentBody g)
        (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (Syn.shift L)))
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
      (chartRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    have dens := density.allOpen.wk.impE Prf.hyp0
    have pos := positive_grid g _ _ dens.andE₁ dens.andE₂
    have hMN := window_guard (Γ := lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) g cap extra (var 0)
      (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)
    exact recentring_of_kernel _ _ _ _ _ _ _ _ (degree_order cap extra (var 0) _ (Syn.shift x))
      (kernel_of_coefficients _ _ _ _ _ _ _ _
        (coefficients_of_nodes _ _ _ _ _ _ _ _ _ (positive_terms_mono _ _ _ _ hMN pos.andE₁)
          (positive_terms_mono _ _ _ _ hMN pos.andE₂) (agree.allOpen.wk.impE Prf.hyp0)
          (caps.allOpen.wk.impE Prf.hyp0) (nodes.allOpen.wk.impE Prf.hyp0)))
  exact wide_pole_contradiction g phase cap extra G T P x B φ density germs guards truncation recentring
    hC₀ initial hs hn hC hcan germ hP hc witness

/-- The finite pole argument from the per-node kernel recentring on the schedule with the constant
cap `c(x)` and the Taylor slack `taylorSlack (constantCap c) g ℓ`, at the precision
`s_t + ℓ(x)`: the truncation guard is derived from the lower bound on the final demand. -/
theorem taylor_node_pole_contradiction (g : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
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
      (nodeKernelRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (caps : Γ ⊢[PRAAx] onSchedule T
      (momentCaps (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) g ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (Syn.shift (capAt ℓ x))))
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
  exact slack_node_pole_contradiction g phase (constantCap c) (taylorSlack (constantCap c) g ℓ) G T P x B (capAt ℓ x) φ
    density germs guards (slack_truncation_on_schedule c g ℓ T P x final) nodes agree caps hC₀ initial hs hn hC
    hcan germ hP hc witness

#print axioms slack_node_pole_contradiction
#print axioms taylor_node_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackSchedulePole
