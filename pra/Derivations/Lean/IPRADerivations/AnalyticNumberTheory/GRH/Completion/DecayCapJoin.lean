import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.InitialGermJoin

/-!
# The stage-zero cap `cap₀` of the normalised joined continuation, paid

Notation of `InitialGermJoin` and `DecayCapWindow`: for a grid `g` the raised grid is
`g' = decayGrid g s₀ c T P` (kernel clock raised by the decay costs of the stage-zero window), the
consumer reads `G = kernelGrid g' c T P` and `s₁ = logInputs g' s₀ c T P`, the normalisation is
`ν = logNorm G s₁ c T P = r + binaryLength(32 (2 + r + c₊) 2^(64u))` (`DecayCapMass`), and the
self germ of the stage zero at the demand `p` is
`F_p = buffer w̃ α (Dg(0,p,x)) (Nw(0,p,x)) (0,x)`.

`InitialGermJoin.join_zero_germ_inputs` asks, at the stage zero and the demand `k` of the stage one,
for the radius-32 cap `cap₀ : |F_p| ≤ c(x)` on `|z| ≤ 32`, `p = contDemand(0, k, x)`. Here:

* `first_demand_step`: `contDemand(0, horizon(1), x) = firstDemand` when `T ≥ 1`
  (`BackwardDemand.horizon_step`), so at the demand of the stage one the window of `F_p` is the
  stage-zero window `N₀` whose decay costs the raised clock pays; `demand_identity`: the same for
  the demand program of `decayGrid g s₀ c T P` against the first demand of the consumer grid
  `kernelGrid (decayGrid g s₀ c T P) c T P` (an identity of programs), i.e. the hypothesis `hk` of
  `block_cap₀` holds at `k = horizon(1)` (the demand of the consumer at the stage zero) when `T ≥ 1`;
* `block_cap₀`: **`cap₀`** for `g'`, `ν = logNorm`, from the source hypotheses (i) of the
  consumer, `w ≥ 1`, `v ≥ 1`, the margin `2(32u + 2) ≤ T u`, the cap floor `1 ≤ c(x)` and the
  demand identity `p = firstDemand(G)`; the decay guard is discharged
  (`DecayCapWindow.decay_guard_paid`);
* `block_cap_stages`: the same with the margin discharged from `T ≥ 68` and `u ≥ 1`
  (`DecayCapWindow.margin_of_stages`): **the margin guard is satisfiable on the join grid**;
* `block_zero_germ_inputs`: `join_zero_germ_inputs` with `cap₀` discharged: the stage-zero germ
  inputs from the length `hC₁` and the overlap of the free germ of the stage one only.

Not proved here (explicit hypotheses): the source hypotheses `srcF`, `srcG`, `unitAtNodes`,
`scalar` (on the joined grid of the consumer), `hv`, `hw`, the margin (or `T ≥ 68`, `u ≥ 1`), the
cap floor `hc1 : 1 ≤ c(x)`, the demand identity `hk` (discharged by `demand_identity` at the
demand of the stage one when `T ≥ 1`), and in `block_zero_germ_inputs` the
stage-one inputs `hC₁` and `overlap`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ChartRecentringGuard (constantCap)
open ContinuationAssembly (saturatedGrid contDemand firstDemand)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound joinInputs joinGrid joinStage joinArgument joinWindowProgram joinWindow)
open OneBlockNodesClocks (kernelGrid logInputs)
open NormalisedJoinPole (normJoinWeight)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open InitialGermJoin (joinSelfGerm join_zero_germ_inputs)
open DecayCapWindow (decayGuard decayGrid decay_guard_paid margin_of_stages)
open DecayCapMass (logNorm stage_ready)
open DecayCapDisk (block_cap_window subst_decayGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the demand of the stage one the stage-zero demand is the first demand (`T ≥ 1`). -/
theorem first_demand_step (G : Grid) (c T P : PTm 1) (x : PTm n) (hT : Γ ⊢[PRAAx] le one (scalarAt T x)) :
    Γ ⊢[PRAAx] ap3 (contDemand G c) zero (horizon (contDemand G c) (scalarAt T x) (scalarAt P x) (succ zero) x) x ≐
      firstDemand G c T P x :=
  (horizon_step (contDemand G c) (scalarAt T x) (scalarAt P x) zero x hT).eqSymm

/-- **The demand identity of `block_cap₀`**, discharged at the demand of the stage one: the
demand program does not read the kernel clock, so the first demand of the consumer grid
`kernelGrid (decayGrid g s₀ c T P) c T P` is that of `decayGrid g s₀ c T P` (an identity of programs),
and `first_demand_step` applies when `T ≥ 1`. -/
theorem demand_identity (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) (hT : Γ ⊢[PRAAx] le one (scalarAt T x)) :
    Γ ⊢[PRAAx] ap3 (contDemand (decayGrid g s₀ c T P) c) zero
        (horizon (contDemand (decayGrid g s₀ c T P) c) (scalarAt T x) (scalarAt P x) (succ zero) x) x ≐
      firstDemand (kernelGrid (decayGrid g s₀ c T P) c T P) c T P x :=
  first_demand_step (decayGrid g s₀ c T P) c T P x hT

/-- **`cap₀`, paid**: the radius-32 cap of the stage-zero self germ of the consumer grid
`kernelGrid (decayGrid g s₀ c T P) c T P` at the demand `p = contDemand(0, k, x)`, for
`ν = logNorm`, when `p` is the first demand. -/
theorem block_cap₀ (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
      (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
        (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid (decayGrid g s₀ c T P) c T P)
          (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid (decayGrid g s₀ c T P) c T P) T)
          (joinBound (kernelGrid (decayGrid g s₀ c T P) c T P) c T P))) M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)) (scalarAt T x*scalarAt g.shiftNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x ≐
      firstDemand (kernelGrid (decayGrid g s₀ c T P) c T P) c T P x) :
    Γ ⊢[PRAAx] diskCap
      (buffer (normJoinWeight (logNorm (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
          (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (joinArgument (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x) x)
        (inst3 (joinWindowProgram (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
          zero (ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x) x)
        (pairT zero x)) (num 32) one (inst2 (constantCap c) zero x) one := by
  let G := kernelGrid (decayGrid g s₀ c T P) c T P
  let s₁ := logInputs (decayGrid g s₀ c T P) s₀ c T P
  let W := joinWindowProgram G s₁ c T P
  let p := ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x
  let p₀ := firstDemand G c T P x
  have hs := stage_ready G s₁ M c T P x srcF srcG unitAtNodes scalar hv
  have paid := decay_guard_paid (Γ := Γ) g s₀ c T P x
  have eW : Γ ⊢[PRAAx] inst3 W zero p₀ x ≐ inst3 W zero p x := congrInst3 W (.eqRefl zero) hk.eqSymm (.eqRefl x)
  have e := Prf.eqSubst (decayGuard (joinStage G s₁ c T P) (var 0) (var 1) : Fm PTm 2)
    ![inst3 W zero p₀ x, pairT zero x] ![inst3 W zero p x, pairT zero x]
    (fun i => by fin_cases i <;> first | exact (eW : Γ ⊢[PRAAx] _ ≐ _) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_decayGuard] using paid)
  have guard : Γ ⊢[PRAAx] decayGuard (joinStage G s₁ c T P) (inst3 W zero p x) (pairT zero x) := by
    simpa [subst_decayGuard] using e
  exact block_cap_window G s₁ c T P _ x _ _ hs hw hv margin guard hc1

/-- **The margin guard is satisfiable on the join grid**: `block_cap₀` with the margin discharged
from `T ≥ 68` and `u ≥ 1`. -/
theorem block_cap_stages (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
      (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
        (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid (decayGrid g s₀ c T P) c T P)
          (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid (decayGrid g s₀ c T P) c T P) T)
          (joinBound (kernelGrid (decayGrid g s₀ c T P) c T P) c T P))) M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hT : Γ ⊢[PRAAx] le (num 68) (scalarAt T x))
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x ≐
      firstDemand (kernelGrid (decayGrid g s₀ c T P) c T P) c T P x) :
    Γ ⊢[PRAAx] diskCap
      (buffer (normJoinWeight (logNorm (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
          (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (joinArgument (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x) x)
        (inst3 (joinWindowProgram (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
          zero (ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x) x)
        (pairT zero x)) (num 32) one (inst2 (constantCap c) zero x) one :=
  block_cap₀ g s₀ M c T P k x srcF srcG unitAtNodes scalar hv hw (margin_of_stages _ _ hT hu) hc1 hk

/-- **The stage-zero germ inputs with `cap₀` discharged**: `join_zero_germ_inputs` for the raised
grid `decayGrid g s₀ c T P` and `ν = logNorm`, from the stage-one inputs `hC₁` and `overlap`. -/
theorem block_zero_germ_inputs (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G' : PTm 3) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
      (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
        (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid (decayGrid g s₀ c T P) c T P)
          (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid (decayGrid g s₀ c T P) c T P) T)
          (joinBound (kernelGrid (decayGrid g s₀ c T P) c T P) c T P))) M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)) (scalarAt T x*scalarAt g.shiftNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x ≐
      firstDemand (kernelGrid (decayGrid g s₀ c T P) c T P) c T P x)
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) k x) ≐ succ (inst3 degreeProgram (succ zero) k x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) k x)
      (buffer (normJoinWeight (logNorm (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
          (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (joinArgument (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x) x)
        (inst3 (joinWindowProgram (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
          zero (ap3 (contDemand (decayGrid g s₀ c T P) c) zero k x) x)
        (pairT zero x)) (k+two)) :
    Γ ⊢[PRAAx] wideGermInputs
      (joinSelfGerm (logNorm (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
        (decayGrid g s₀ c T P) s₀ c T P G') (constantCap c) (contDemand (decayGrid g s₀ c T P) c) zero k x :=
  join_zero_germ_inputs _ (decayGrid g s₀ c T P) s₀ c T P G' k x
    (block_cap₀ g s₀ M c T P k x srcF srcG unitAtNodes scalar hv hw margin hc1 hk) hC₁ overlap

#print axioms first_demand_step
#print axioms demand_identity
#print axioms block_cap₀
#print axioms block_cap_stages
#print axioms block_zero_germ_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapJoin
