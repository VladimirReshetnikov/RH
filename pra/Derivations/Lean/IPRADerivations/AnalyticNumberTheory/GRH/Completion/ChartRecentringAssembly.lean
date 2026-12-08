import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapAssembly

/-!
# The finite pole argument with the truncation guard derived and the recentring reduced to its head

`WideCapAssembly.wide_pole_contradiction` takes, at every stage `t < T` of the backward schedule,
the truncation guard `WideCapOverlap.truncationGuard` and the recentring
`WideCapOverlap.chartRecentring` as hypotheses. Here the schedule is the variant of
`ActualScheduleClock` with a cap program constant in the stage, `cap(t,x) = c(x)`
(`ChartRecentringGuard.constantCap c`), and no slack (`ChartRecentringGuard.noSlack`). Then:

* the truncation guard at every stage is derived from one lower bound on the final demand,
  `5 (52 + 4 (b₃ + b₄)) ≤ P` with `b₃ = binaryLength (3(c(x)+1))`, `b₄ = binaryLength (4(c(x)+1))`
  (`ChartRecentringGuard.truncation_on_schedule`); the same bound gives `5 ≤ P`;
* the recentring at every stage is derived from the kernel recentring
  `ChartRecentringHead.kernelRecentring` at that stage (`recentring_of_kernel`; the exact binomial
  expansion is proved in `ChartRecentringExpansion`, and `d' ≤ d` holds on the schedule).

`chart_pole_contradiction` is `wide_pole_contradiction` for this schedule with `truncation`,
`recentring` and `hP` replaced by `final` and `kernel`.

Not proved here (the complete list of hypotheses of `chart_pole_contradiction`): on the schedule,
`density`, `germs` (the wide germ inputs), `guards` (the grid guards) and `kernel` (the kernel
recentring `|F'_M(v/8) - H_(d')(v)| ≤ 2^-(k+3)` on `|v| ≤ 1`); `hC₀`, `initial` at the stage zero;
`hs`, `hn`, `hC`, `hcan`, `germ` at the stage `T`; the lower bound `final` on `P`; the pole test
`hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringAssembly

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail halfDegree)
open ActualScheduleWindow (windowProgram gridGuards)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open WideCapOverlap (chartRecentring schedule_orders)
open WideCapAssembly (wideGermInputs wide_pole_contradiction)
open ChartRecentringGuard (constantCap capAt noSlack lengthSum truncation_on_schedule)
open ChartRecentringHead (kernelRecentring recentring_of_kernel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- On the schedule the degree of the stage `t+1` is at most the degree of the stage `t`. -/
theorem degree_order (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (inst3 degreeProgram (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) := by
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  have hmd := orders.andE₁
  have h5 := orders.andE₂.andE₂.andE₂
  ipra_le sl hmd+sl h5+4*𝔞 (inst3 degreeProgram (succ t) k x)+4

/-- The finite pole argument on the schedule with the constant cap `c(x)` and no slack. With
`Nw = windowProgram g (constantCap c)`, `Dg = degreeProgram`, `D = demand (constantCap c) noSlack`,
`k_t = horizon D T P (t+1) x`: the density inputs, the wide germ inputs, the grid guards and the
kernel recentring at every stage `t < T`, the initial agreement at the stage zero, the density inputs
and the germ at the stage `T`, the lower bound `5 (52 + 4 (b₃ + b₄)) ≤ P` on the final demand and a
certified lower bound `2(B+1)+1` for one phase-modulated quadrature of the window of the stage `T`
derive every formula. -/
theorem chart_pole_contradiction (g : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g (constantCap c)) (demand (constantCap c) noSlack) (var 0)
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
        (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) noSlack) (var 0)
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
        (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g
        (num 32*tail (constantCap c) (var 0)
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (var 0) (Syn.shift x)))
    (kernel : Γ ⊢[PRAAx] onSchedule T
      (kernelRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0))
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0)
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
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
  have hP : Γ ⊢[PRAAx] le (num 5) P := le_trans (by ipra_le 255+20*𝔞 (lengthSum (capAt c x))) final
  have recentring : Γ ⊢[PRAAx] onSchedule T
      (chartRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0))
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0)
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    exact recentring_of_kernel _ _ _ _ _ _ _ _
      (degree_order (constantCap c) noSlack (var 0) _ (Syn.shift x)) (kernel.allOpen.wk.impE Prf.hyp0)
  exact wide_pole_contradiction g phase (constantCap c) noSlack G T P x B φ density germs guards
    (truncation_on_schedule c T P x final) recentring hC₀ initial hs hn hC hcan germ hP hc witness

#print axioms chart_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringAssembly
