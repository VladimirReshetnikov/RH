import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoGerms

/-!
# The free-numerator continuation with the stage-zero germ inputs wired in

Notation of `FreeNumeratorTop`, `FreeNumeratorDecay`, `FreeNumeratorNorm`: for a base grid `g` with
its own kernel numerator `j` (shift `u/v`, kernel denominator `w`), the raised grid is
`g' = freeDecayGrid g s₀ c T P`, the consumer reads `freeConsGrid = freeKernelGrid g' c T P` and
`freeConsInputs = freeLogInputs g' s₀ c T P`, the normalisation is
`ν = freeConsNorm = freeLogNorm freeConsGrid freeConsInputs c T P`, and the germ program is
`freeSelfGerm ν g' s₀ c T P G'` (the stage-zero germ is the window's own Taylor polynomial `F_p`, the
germs `G'` of the stages `t ≥ 1` are free). `k₁ = freeStageOne g s₀ c T P x` is the demand of the
stage one (`horizon` of the demand program at `t = 1`).

* `free_block_cap₀`: `DecayCapJoin.block_cap₀` on the free grid: the radius-32 cap of `F_p` from the
  source hypotheses, `v, w ≥ 1`, the **free margin** `2(32u + 2) w ≤ j` (`σ₀ = j/w ≥ 64u + 4`),
  `1 ≤ c(x)` and the demand identity `hk` (discharged at `k = k₁` by `free_demand_identity` when
  `T ≥ 1`); the decay guard is paid by `FreeNumeratorDecay.free_decay_guard_paid`;
* `free_block_zero_germ_inputs`: the stage-zero germ inputs (`wideGermInputs` at `t = 0`) from the
  stage-one length `hC₁` and overlap only;
* `schedule_from_zero`: `onSchedule T (wideGermInputs … (var 0) …)` from its instance at the stage
  zero and its restriction to the stages `0 < t < T` (case split `t = 0 ∨ t = s + 1`);
* `free_decay_contradiction`: **the top theorem of the chain on the free-numerator grid**:
  `FreeNumeratorTop.free_self_germ_contradiction` for the grid `g'` and `ν = freeConsNorm`, with the
  stage-zero part of `germs` discharged by `free_block_zero_germ_inputs` at `k = k₁`.

Not proved here (explicit hypotheses of `free_decay_contradiction`): (i) `srcF`, `srcG`,
`unitAtNodes`, `scalar` (on the consumer grid); (ii) `germsPos` (the germ inputs at the stages
`0 < t < T(x)`), the stage-one inputs `hC₁`, `overlap` (at `k₁`), and `hC`, `hcan`, `germ` at the
stage `T(x)`; (iv) `hc`, `witness`; (v) `hu`, `hv`, `hw`, `final`; the non-saturation
`room : T(x) u w ≤ j · 2v`; `hT : 0 < T(x)`; the free margin `2(32u + 2) w ≤ j`; the cap floor
`1 ≤ c(x)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon subst_horizon)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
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
open SlackScheduleStage (kernelRoom)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (contDemand nextDemand firstDemand)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound)
open DecayCapWindow (decayGuard)
open DecayCapDisk (subst_decayGuard)
open DecayCapJoin (first_demand_step)
open JoinNoGoGerms (subst_wideGerm)
open FreeNumeratorGrid (freeInputs freeGrid freeStage freeWindowProgram freeArgument freeWindow freeNormWeight)
open FreeNumeratorTop (freeKernelGrid freeLogInputs freeSelfGerm free_self_germ_contradiction free_zero_germ_inputs)
open FreeNumeratorDecay (freeDecayGrid free_decay_guard_paid)
open FreeNumeratorNorm (freeLogNorm free_stage_ready)
open FreeNumeratorDisk (free_block_cap_window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The consumer data -/

/-- The consumer grid `freeKernelGrid (freeDecayGrid g s₀ c T P) c T P`. -/
abbrev freeConsGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  freeKernelGrid (freeDecayGrid g s₀ c T P) c T P

/-- The consumer configuration `freeLogInputs (freeDecayGrid g s₀ c T P) s₀ c T P`. -/
abbrev freeConsInputs (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Inputs :=
  freeLogInputs (freeDecayGrid g s₀ c T P) s₀ c T P

/-- The normalisation `ν = freeLogNorm` of the consumer. -/
abbrev freeConsNorm (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 :=
  freeLogNorm (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P

/-- The demand `k₁` of the stage one. -/
abbrev freeStageOne (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  horizon (contDemand (freeDecayGrid g s₀ c T P) c) (scalarAt T x) (scalarAt P x) (succ zero) x

/-- **The demand identity** at the demand of the stage one (`T ≥ 1`). -/
theorem free_demand_identity (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hT : Γ ⊢[PRAAx] le one (scalarAt T x)) :
    Γ ⊢[PRAAx] ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero (freeStageOne g s₀ c T P x) x ≐
      firstDemand (freeConsGrid g s₀ c T P) c T P x :=
  first_demand_step (freeDecayGrid g s₀ c T P) c T P x hT

/-! ### `cap₀`, paid -/

/-- **`cap₀` on the free grid**: the radius-32 cap of the stage-zero self germ of the consumer at the
demand `p = contDemand(0, k, x)`, for `ν = freeConsNorm`, under the free margin `2(32u + 2) w ≤ j`. -/
theorem free_block_cap₀ (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P) (le one M)
      (freeWindow (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (freeInputs (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P))
        (lift (oneOrder (freeConsGrid g s₀ c T P) (joinBound (freeConsGrid g s₀ c T P) c T P))) M)
      (freeWindow (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x ≐
      firstDemand (freeConsGrid g s₀ c T P) c T P x) :
    Γ ⊢[PRAAx] diskCap
      (buffer (freeNormWeight (freeConsNorm g s₀ c T P) (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
        (freeArgument (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x) x)
        (inst3 (freeWindowProgram (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
          zero (ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x) x)
        (pairT zero x)) (num 32) one (inst2 (constantCap c) zero x) one := by
  let G := freeConsGrid g s₀ c T P
  let s₁ := freeConsInputs g s₀ c T P
  let W := freeWindowProgram G s₁ c T P
  let p := ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x
  let p₀ := firstDemand G c T P x
  have hs := free_stage_ready G s₁ M c T P x srcF srcG unitAtNodes scalar hv
  have paid := free_decay_guard_paid (Γ := Γ) g s₀ c T P x
  have eW : Γ ⊢[PRAAx] inst3 W zero p₀ x ≐ inst3 W zero p x := congrInst3 W (.eqRefl zero) hk.eqSymm (.eqRefl x)
  have e := Prf.eqSubst (decayGuard (freeStage G s₁ c T P) (var 0) (var 1) : Fm PTm 2)
    ![inst3 W zero p₀ x, pairT zero x] ![inst3 W zero p x, pairT zero x]
    (fun i => by fin_cases i <;> first | exact (eW : Γ ⊢[PRAAx] _ ≐ _) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_decayGuard] using paid)
  have guard : Γ ⊢[PRAAx] decayGuard (freeStage G s₁ c T P) (inst3 W zero p x) (pairT zero x) := by
    simpa [subst_decayGuard] using e
  exact free_block_cap_window G s₁ c T P _ x _ _ hs hw hv margin guard hc1

/-- **The stage-zero germ inputs with `cap₀` discharged** on the free grid, from the stage-one length
`hC₁` and overlap. -/
theorem free_block_zero_germ_inputs (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G' : PTm 3) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P) (le one M)
      (freeWindow (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (freeInputs (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P))
        (lift (oneOrder (freeConsGrid g s₀ c T P) (joinBound (freeConsGrid g s₀ c T P) c T P))) M)
      (freeWindow (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x ≐
      firstDemand (freeConsGrid g s₀ c T P) c T P x)
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) k x) ≐ succ (inst3 degreeProgram (succ zero) k x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) k x)
      (buffer (freeNormWeight (freeConsNorm g s₀ c T P) (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
        (freeArgument (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x) x)
        (inst3 (freeWindowProgram (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
          zero (ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero k x) x)
        (pairT zero x)) (k+two)) :
    Γ ⊢[PRAAx] wideGermInputs (freeSelfGerm (freeConsNorm g s₀ c T P) (freeDecayGrid g s₀ c T P) s₀ c T P G')
      (constantCap c) (contDemand (freeDecayGrid g s₀ c T P) c) zero k x :=
  free_zero_germ_inputs _ (freeDecayGrid g s₀ c T P) s₀ c T P G' k x
    (free_block_cap₀ g s₀ M c T P k x srcF srcG unitAtNodes scalar hv hw margin hc1 hk) hC₁ overlap

/-! ### Splitting the schedule at the stage zero -/

/-- **The germ inputs on the schedule** from the stage zero and the stages `0 < t < T`. -/
theorem schedule_from_zero (G : PTm 3) (cap : PTm 2) (D : PR 3) (Tx Px x : PTm n)
    (h0 : Γ ⊢[PRAAx] wideGermInputs G cap D zero (horizon D Tx Px (succ zero) x) x)
    (hpos : Γ ⊢[PRAAx] onSchedule Tx (lt zero (var 0) ⟶
      wideGermInputs G cap D (var 0) (horizon D (Syn.shift Tx) (Syn.shift Px) (succ (var 0)) (Syn.shift x)) (Syn.shift x))) :
    Γ ⊢[PRAAx] onSchedule Tx
      (wideGermInputs G cap D (var 0) (horizon D (Syn.shift Tx) (Syn.shift Px) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) := by
  have h0' : Γ.map Fm.shift ⊢[PRAAx] wideGermInputs G cap D zero
      (horizon D (Syn.shift Tx) (Syn.shift Px) (succ zero) (Syn.shift x)) (Syn.shift x) := by
    simpa only [Fm.shift, subst_wideGerm, subst_horizon, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using h0.shift
  refine .allI (.impI ?_)
  refine .orE (zero_or_succ (var 0)) ?_ ?_
  · have hz : ((var 0 ≐ zero) :: lt (var 0) (Syn.shift Tx) :: Γ.map Fm.shift) ⊢[PRAAx] (zero : PTm (n+1)) ≐ var 0 :=
      Prf.hyp0.eqSymm
    exact LeanProofs.IPRA.eqSubst1_of_eq
      (wideGermInputs G cap D (var 0) (horizon D (Syn.shift (Syn.shift Tx)) (Syn.shift (Syn.shift Px)) (succ (var 0))
        (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift x)))
      (by simp only [subst_wideGerm, subst_horizon, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
        ConciseIPRA.PTm.subst_succ])
      (by simp only [subst_wideGerm, subst_horizon, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero,
        ConciseIPRA.PTm.subst_succ])
      hz h0'.wk.wk
  · have hl : ((var 0 ≐ succ (pred (var 0))) :: lt (var 0) (Syn.shift Tx) :: Γ.map Fm.shift) ⊢[PRAAx]
        lt zero (var 0) :=
      lt_congr (.eqRefl _) Prf.hyp0.eqSymm (LeanProofs.IPRA.zero_lt_succ (pred (var 0)))
    exact ((hpos.allOpen.wk.wk.impE Prf.hyp1).impE hl)

/-! ### The top theorem on the free-numerator grid -/

/-- **The free-numerator continuation with the stage-zero germ inputs wired in.**
`free_self_germ_contradiction` for the raised grid `freeDecayGrid g s₀ c T P` and `ν = freeConsNorm`,
with the germ inputs of the stage zero discharged (`free_block_zero_germ_inputs` at the demand `k₁` of
the stage one); the germ inputs are required only at the stages `0 < t < T(x)`. -/
theorem free_decay_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P) (le one M)
      (freeWindow (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (freeInputs (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P))
        (lift (oneOrder (freeConsGrid g s₀ c T P) (joinBound (freeConsGrid g s₀ c T P) c T P))) M)
      (freeWindow (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P x) x)
    -- (ii) the germs: the stages `0 < t < T(x)`, the stage-one inputs, the stage `T(x)`
    (germsPos : Γ ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs (freeSelfGerm (freeConsNorm g s₀ c T P) (freeDecayGrid g s₀ c T P) s₀ c T P G') (constantCap c)
        (contDemand (freeDecayGrid g s₀ c T P) c) (var 0) (nextDemand (freeDecayGrid g s₀ c T P) c T P x) (Syn.shift x)))
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) (freeStageOne g s₀ c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (freeStageOne g s₀ c T P x) x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (freeStageOne g s₀ c T P x) x)
      (buffer (freeNormWeight (freeConsNorm g s₀ c T P) (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
        (freeArgument (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero (freeStageOne g s₀ c T P x) x) x)
        (inst3 (freeWindowProgram (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
          zero (ap3 (contDemand (freeDecayGrid g s₀ c T P) c) zero (freeStageOne g s₀ c T P x) x) x)
        (pairT zero x)) (freeStageOne g s₀ c T P x+two))
    (hC : Γ ⊢[PRAAx] length (inst3 (freeSelfGerm (freeConsNorm g s₀ c T P) (freeDecayGrid g s₀ c T P) s₀ c T P G')
        (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients
      (inst3 (freeSelfGerm (freeConsNorm g s₀ c T P) (freeDecayGrid g s₀ c T P) s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap
      (inst3 (freeSelfGerm (freeConsNorm g s₀ c T P) (freeDecayGrid g s₀ c T P) s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (num 4) one B one)
    -- (iv) the pole test (on the normalised quadrature)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (freeWindowProgram (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase
          (freeNormWeight (freeConsNorm g s₀ c T P) (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P)
          (freeArgument (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P))
        (inst3 (freeWindowProgram (freeConsGrid g s₀ c T P) (freeConsInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] φ := by
  have zero₀ := free_block_zero_germ_inputs g s₀ M c T P G' (freeStageOne g s₀ c T P x) x srcF srcG unitAtNodes scalar
    hv hw margin hc1 (free_demand_identity g s₀ c T P x hT) hC₁ overlap
  have germs := schedule_from_zero _ (constantCap c) (contDemand (freeDecayGrid g s₀ c T P) c)
    (scalarAt T x) (scalarAt P x) x zero₀ germsPos
  exact free_self_germ_contradiction (freeConsNorm g s₀ c T P) (freeDecayGrid g s₀ c T P) s₀ M c T P phase G' x B φ
    srcF srcG unitAtNodes scalar germs hC hcan germ hc witness hu hv hw final room

#print axioms free_block_cap₀
#print axioms free_block_zero_germ_inputs
#print axioms schedule_from_zero
#print axioms free_decay_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorJoin
