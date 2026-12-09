import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainMoments

/-!
# Sanity check: the split chain with equal grids is the one-grid chain

With the density grid equal to the kernel grid the split weight is the weight of the grid
(`AnchoredChainGrid.split_self`, `splitWeightBody g g = weightBody g` by `rfl`), and the two inputs of
the kernel grid that the split chain adds are consequences of the density inputs: `sourceReady g (t,x)`
is the first half of `densityInputs g … t k x`, and `1 ≤ v'(g)` at the stage `T` is part of
`sourceReady g (T,x)`.

Proved here: `taylor_observed_of_split`, the statement of
`MomentCapsPole.taylor_observed_pole_contradiction` (verbatim, one grid `g`), derived from
`SplitChainMoments.split_taylor_observed_pole_contradiction` at `gd = gk = g`. So the generalisation
loses nothing.

Not proved here: the hypotheses of `taylor_observed_pole_contradiction`, which this theorem keeps.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainSelf

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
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
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree)
open SlackScheduleProgram (taylorSlack slackOffset)
open MomentCapsPole (capRoom)
open SplitChainMoments (split_taylor_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `MomentCapsPole.taylor_observed_pole_contradiction`, derived from the split chain with equal
grids. -/
theorem taylor_observed_of_split (g : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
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
    Γ ⊢[PRAAx] φ :=
  split_taylor_observed_pole_contradiction g g phase c ℓ G T P x B φ density
    (.allI (.impI (density.allOpen.wk.impE Prf.hyp0).andE₁)) germs guards nodes agree room hC₀ initial hs hn
    hs.andE₂.andE₂.andE₁ hC hcan germ final hc witness

#print axioms taylor_observed_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainSelf
