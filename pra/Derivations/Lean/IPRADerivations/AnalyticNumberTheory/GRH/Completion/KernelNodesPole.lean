import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesReduction

/-!
# The finite pole argument from the per-node kernel recentring

`ChartRecentringCoefficients.coefficient_pole_contradiction` takes, at every stage `t < T` of the
schedule with the constant cap `c(x)` and no slack, the coefficient recentring
`coefficientRecentring` at the precision `s_t = (k_t+3) + (d'_t+1)`. Here that hypothesis is
replaced by three statements on the schedule, with a fixed cap exponent `L`:

* `nodeKernelRecentring` at the precision `s_t + L`: for every `j ≤ d'_t` and every node `i` of the
  window `M_t` of the stage `t+1`, `|w_i(t+1,x) - w_i(t,x) E_(d_t+1-j)(a_i(t,x)/2)| ≤ w_i(t,x)/2^(s_t+L)`;
* `argumentsAgree`: the Taylor arguments at `(t+1,x)` and `(t,x)` agree on the window `M_t`;
* `momentCaps`: the moments `c_j(M_t,(t,x)) ≤ 2^L` for `j ≤ d'_t`.

The positivity of the weights and arguments at `(t,x)` on the window `M_t` is derived from the
density inputs of the stage `t` (`positive_grid` on the window `N_t ≥ M_t`,
`ActualScheduleWindow.window_guard`). `KernelNodesReduction.coefficients_of_nodes` then gives the
coefficient recentring at every stage.

Not proved here (the complete list of hypotheses of `node_pole_contradiction`): on the schedule,
`density`, `germs`, `guards` (as in `chart_pole_contradiction`), `nodes`, `agree`, `caps`; `hC₀`,
`initial` at the stage zero; `hs`, `hn`, `hC`, `hcan`, `germ` at the stage `T`; the lower bound
`final` on `P`; the pole test `hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesPole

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
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt noSlack lengthSum)
open ChartRecentringCoefficients (coefficientRecentring coefficient_pole_contradiction)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps coefficients_of_nodes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `ChartRecentringCoefficients.coefficient_pole_contradiction` with the coefficient recentring at
every stage replaced by the per-node kernel recentring at the precision `s_t + L`, the agreement of
the Taylor arguments of consecutive stages, and the moment caps `2^L`. -/
theorem node_pole_contradiction (g : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B L : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g (constantCap c)) (demand (constantCap c) noSlack) (var 0)
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (nodeKernelRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift L)))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (caps : Γ ⊢[PRAAx] onSchedule T
      (momentCaps (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (Syn.shift L)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) noSlack) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) noSlack) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
        (inst3 (windowProgram g (constantCap c)) zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
      (horizon (demand (constantCap c) noSlack) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 (windowProgram g (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x))) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram g (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 (windowProgram g (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have coefficients : Γ ⊢[PRAAx] onSchedule T
      (coefficientRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))) := by
    refine .allI (.impI ?_)
    have dens := density.allOpen.wk.impE Prf.hyp0
    have pos := positive_grid g _ _ dens.andE₁ dens.andE₂
    have hMN := window_guard (Γ := lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) g (constantCap c) noSlack (var 0)
      (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)
    exact coefficients_of_nodes _ _ _ _ _ _ _ _ _ (positive_terms_mono _ _ _ _ hMN pos.andE₁)
      (positive_terms_mono _ _ _ _ hMN pos.andE₂) (agree.allOpen.wk.impE Prf.hyp0) (caps.allOpen.wk.impE Prf.hyp0)
      (nodes.allOpen.wk.impE Prf.hyp0)
  exact coefficient_pole_contradiction g phase c G T P x B φ density germs guards coefficients hC₀ initial hs hn hC
    hcan germ final hc witness

#print axioms node_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesPole
