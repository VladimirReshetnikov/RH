import IPRADerivations.AnalyticNumberTheory.GRH.Completion.InitialGermSelf
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinTop

/-!
# The normalised joined continuation with the stage-zero self germ: `initial` and `hC₀` discharged

Notation of `NormalisedJoinTop`: the one-block grid `g' = kernelGrid g c T P`, the configuration
`s' = logInputs g s₀ c T P`, the normalised weights `w̃ = normJoinWeight ν g' s' c T P`, the arguments
`a = joinArgument g' s' c T P`, the window program `Nw = joinWindowProgram g' s' c T P`, the degree
program `Dg = degreeProgram` and the first demand `p₀ = firstDemand g c T P x`.

`NormalisedJoinTop.normalised_join_contradiction` takes a free germ program `G` and, at the stage
zero, the hypotheses `hC₀` (length of `G(0,p₀,x)`) and `initial` (`|F_(p₀) - G(0,p₀,x)| ≤ 2^(-p₀)` on
`|z| ≤ 1/8`, `F_p` the Taylor polynomial of degree `Dg(0,p,x)` of the normalised stage-zero
quadrature over its window `Nw(0,p,x)`).

Here the germ program is `joinSelfGerm ν g s₀ c T P G' = stageGerm (selfGerm w̃ a Nw) G'`
(`InitialGermSelf`): the stage-zero germ IS the window's own Taylor polynomial `F_p`, at every demand
`p`; the germs `G'` of the stages `t ≥ 1` are free.

* `self_germ_join_contradiction`: `normalised_join_contradiction` for this germ program, with
  `hC₀` and `initial` discharged (error zero). Every other hypothesis is verbatim, with `G` replaced
  by `joinSelfGerm ν g s₀ c T P G'`.
* `join_zero_germ_inputs`: the stage-zero part of `germs` (`wideGermInputs` at the stage `0`) for this
  germ program from the radius-32 cap of `F_p`, the length of `G'(1,k,x)` and the overlap of
  `G'(1,k,x)` with `F_p` (the length and the canonical form of the stage-zero germ are discharged).

Not proved here (explicit hypotheses of `self_germ_join_contradiction`): those of
`normalised_join_contradiction` except `hC₀` and `initial`, namely (i) `srcF`, `srcG`,
`unitAtNodes`, `scalar`; (ii) `germs` (which at the stage zero now asks for the radius-32 cap of
`F_p` and the overlap of `G'(1)` with `F_p`; see `join_zero_germ_inputs`), `hC`, `hcan`, `germ`;
(iv) `hc`, `witness`; (v) `hu`, `hv`, `hw`, `final`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.InitialGermJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (saturatedGrid contDemand nextDemand firstDemand)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound joinInputs joinGrid joinArgument joinWindowProgram joinWindow)
open OneBlockNodesClocks (kernelGrid logInputs)
open NormalisedJoinPole (normJoinWeight)
open NormalisedJoinTop (normalised_join_contradiction)
open InitialGermSelf (selfGerm stageGerm stage_initial stage_length stage_zero_germ_inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stage-zero self germ of the normalised joined quadrature, in the variables `(demand, datum)`. -/
abbrev joinSelf (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  selfGerm (normJoinWeight ν (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
    (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
    (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)

/-- **The germ program**: the self germ at the stage zero, `G'` at the stages `t ≥ 1`. -/
abbrev joinSelfGerm (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) : PTm 3 :=
  stageGerm (joinSelf ν g s₀ c T P) G'

/-- **The normalised joined continuation with the stage-zero self germ.**
`normalised_join_contradiction` for `G = joinSelfGerm ν g s₀ c T P G'`, with `hC₀` and `initial`
discharged; every other hypothesis verbatim. -/
theorem self_germ_join_contradiction (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid g c T P) (logInputs g s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid g c T P) T) (joinBound (kernelGrid g c T P) c T P))) M)
      (joinWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x) x)
    -- (ii) the germs (of the normalised quadrature)
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs (joinSelfGerm ν g s₀ c T P G') (constantCap c) (contDemand g c) (var 0)
        (nextDemand g c T P x) (Syn.shift x)))
    (hC : Γ ⊢[PRAAx] length (inst3 (joinSelfGerm ν g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 (joinSelfGerm ν g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 (joinSelfGerm ν g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (num 4) one B one)
    -- (iv) the pole test (on the normalised quadrature)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (normJoinWeight ν (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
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
    Γ ⊢[PRAAx] φ :=
  normalised_join_contradiction ν g s₀ M c T P phase (joinSelfGerm ν g s₀ c T P G') x B φ
    srcF srcG unitAtNodes scalar germs
    (stage_length _ _ _ G' (firstDemand g c T P x) x)
    (stage_initial _ _ _ G' (firstDemand g c T P x) x)
    hC hcan germ hc witness hu hv hw final

/-- **The stage-zero germ inputs** of `joinSelfGerm ν g s₀ c T P G'` at a demand `k` of the stage one,
with `p = D(0,k,x)`, `D = contDemand g c`: from the radius-32 cap `|F_p| ≤ c(x)`, the length of
`G'(1,k,x)` and the overlap of `G'(1,k,x)` with `F_p`. -/
theorem join_zero_germ_inputs (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) (k x : PTm n)
    (cap₀ : Γ ⊢[PRAAx] diskCap
      (buffer (normJoinWeight ν (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero k x) x)
        (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) zero
          (ap3 (contDemand g c) zero k x) x)
        (pairT zero x)) (num 32) one (inst2 (constantCap c) zero x) one)
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) k x) ≐ succ (inst3 degreeProgram (succ zero) k x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) k x)
      (buffer (normJoinWeight ν (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero k x) x)
        (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) zero
          (ap3 (contDemand g c) zero k x) x)
        (pairT zero x)) (k+two)) :
    Γ ⊢[PRAAx] wideGermInputs (joinSelfGerm ν g s₀ c T P G') (constantCap c) (contDemand g c) zero k x :=
  stage_zero_germ_inputs _ _ _ G' (constantCap c) (contDemand g c) k x cap₀ hC₁ overlap

#print axioms self_germ_join_contradiction
#print axioms join_zero_germ_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.InitialGermJoin
