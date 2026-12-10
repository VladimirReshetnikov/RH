import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OffAxisTop

/-!
# The node-source continuation with the germ hypotheses stated on the free germ program

`OffAxisTop.node_join_contradiction_germ` states its germ hypotheses on the program
`nodeSelfGerm g s₀ c T P G' = stageGerm (self germ) G'`: the window's own Taylor polynomial at the
stage zero and the free program `G'` at the stages `t ≥ 1`. A supplier of germs produces statements
about `G'` itself. This module transports them.

For arbitrary terms in an arbitrary context:

* `stage_germ_pos`: at a stage `t > 0`, `stageGerm G₀ G' (t,p,x) ≐ G'(t,p,x)`;
* `positive_germ_inputs`: `wideGermInputs G' cap D t k x` and `0 < t` give
  `wideGermInputs (stageGerm G₀ G') cap D t k x`;
* `positive_germs_on_schedule`: the same under the binder of the schedule, in the exact form of the
  hypothesis `germsPos`;
* `final_germ_inputs`: the length, the canonical coefficients and the cap on `|ζ| ≤ 4` of
  `G'(T,P,x)` give those of `stageGerm G₀ G'` at a stage `T > 0` (the hypotheses `hC`, `hcan`,
  `germ`);
* `germ_join_contradiction`: `node_join_contradiction_germ` with the four hypotheses `germsPos`,
  `hC`, `hcan`, `germ` stated on `G'`.

Not proved here: every hypothesis of `node_join_contradiction_germ` remains a hypothesis of
`germ_join_contradiction`, in the same form except for the four germ hypotheses, which are stated
on `G'`: (i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`; (ii) `germsPos`, `hC₁`, `overlap`,
`hC`, `hcan`, `germ`; (iv) `hc`, `test`; (v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`,
`hc1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinGerms

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand nextDemand)
open InitialGermSelf (stageGerm stage_germ_succ length_of_eq canonical_of_eq disk_cap_of_eq overlap_of_eq)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeSelfGerm nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open OffAxisTop (node_join_contradiction_germ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The stage germ at a positive stage -/

/-- At a stage `t > 0` the stage germ is the free germ. -/
theorem stage_germ_pos (G₀ : PTm 2) (G' : PTm 3) (t p x : PTm n) (ht : Γ ⊢[PRAAx] lt zero t) :
    Γ ⊢[PRAAx] inst3 (stageGerm G₀ G') t p x ≐ inst3 G' t p x := by
  have h1 : Γ ⊢[PRAAx] le one t := ht
  have e : Γ ⊢[PRAAx] t ≐ succ (pred t) := Common.pos_of_one_le h1
  exact (congrInst3 (stageGerm G₀ G') e (.eqRefl p) (.eqRefl x)).eqTrans
    ((stage_germ_succ G₀ G' (pred t) p x).eqTrans (congrInst3 G' e.eqSymm (.eqRefl p) (.eqRefl x)))

/-- **The wide germ inputs of a positive stage**, from those of the free germ. -/
theorem positive_germ_inputs (G₀ : PTm 2) (G' : PTm 3) (cap : PTm 2) (D : PR 3) (t k x : PTm n)
    (ht : Γ ⊢[PRAAx] lt zero t) (h : Γ ⊢[PRAAx] wideGermInputs G' cap D t k x) :
    Γ ⊢[PRAAx] wideGermInputs (stageGerm G₀ G') cap D t k x := by
  have e0 := stage_germ_pos G₀ G' t (ap3 D t k x) x ht
  have e1 := stage_germ_succ (Γ := Γ) G₀ G' t k x
  simp only [wideGermInputs] at h ⊢
  exact .andI (length_of_eq _ _ _ e0 h.andE₁) (.andI (canonical_of_eq _ _ _ _ e0 h.andE₂.andE₁)
    (.andI (disk_cap_of_eq _ _ _ _ _ _ e0 h.andE₂.andE₂.andE₁)
      (.andI (length_of_eq _ _ _ e1 h.andE₂.andE₂.andE₂.andE₁)
        (overlap_of_eq _ _ _ _ _ e1 e0 h.andE₂.andE₂.andE₂.andE₂))))

/-- **The wide germ inputs at the positive stages of the schedule**, in the form of `germsPos`. -/
theorem positive_germs_on_schedule (G₀ : PTm 2) (G' : PTm 3) (cap : PTm 2) (D : PR 3) (T : PTm n)
    (k x : PTm (n+1))
    (h : Γ ⊢[PRAAx] onSchedule T (lt zero (var 0) ⟶ wideGermInputs G' cap D (var 0) k x)) :
    Γ ⊢[PRAAx] onSchedule T (lt zero (var 0) ⟶ wideGermInputs (stageGerm G₀ G') cap D (var 0) k x) := by
  unfold onSchedule at h ⊢
  exact .allI (.impI (.impI (positive_germ_inputs G₀ G' cap D (var 0) k x Prf.hyp0
    ((h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0))))

/-- **The germ of the last stage**, from that of the free germ, at a stage `T > 0`. -/
theorem final_germ_inputs (G₀ : PTm 2) (G' : PTm 3) (T P x B : PTm n) (hT : Γ ⊢[PRAAx] lt zero T)
    (hC : Γ ⊢[PRAAx] length (inst3 G' T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G' T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G' T P x) (num 4) one B one) :
    Γ ⊢[PRAAx] (length (inst3 (stageGerm G₀ G') T P x) ≐ succ (inst3 degreeProgram T P x)) ⋏
      canonicalCoefficients (inst3 (stageGerm G₀ G') T P x) (inst3 degreeProgram T P x)
        (succ (inst3 degreeProgram T P x)) ⋏
      diskCap (inst3 (stageGerm G₀ G') T P x) (num 4) one B one :=
  let e0 := stage_germ_pos G₀ G' T P x hT
  .andI (length_of_eq _ _ _ e0 hC) (.andI (canonical_of_eq _ _ _ _ e0 hcan) (disk_cap_of_eq _ _ _ _ _ _ e0 germ))

/-! ### The endpoint with the germ hypotheses on the free germ program -/

/-- **The node-source continuation with the germ hypotheses stated on `G'`.** The hypotheses of
`OffAxisTop.node_join_contradiction_germ`, with `germsPos`, `hC`, `hcan`, `germ` stated on the free
germ program `G'` of the stages `t ≥ 1` instead of `nodeSelfGerm g s₀ c T P G'`. -/
theorem germ_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B Q z : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the germs, on the free germ program
    (germsPos : Γ ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs G' (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hC : Γ ⊢[PRAAx] length (inst3 G' (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G' (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G' (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iv) the phases and the off-axis test
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (test : Γ ⊢[PRAAx] germTest phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x) Q z B)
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
    Γ ⊢[PRAAx] φ :=
  let fin := final_germ_inputs (NodeJoinTop.nodeSelf g s₀ c T P) G' (scalarAt T x) (scalarAt P x) x B hT hC hcan germ
  node_join_contradiction_germ g s₀ M c T P phase G' x B Q z φ srcF srcG clock unitAtNodes scalar
    (positive_germs_on_schedule (NodeJoinTop.nodeSelf g s₀ c T P) G' (constantCap c) (contDemand g c) (scalarAt T x)
      (nextDemand g c T P x) (Syn.shift x) germsPos)
    hC₁ overlap fin.andE₁ fin.andE₂.andE₁ fin.andE₂.andE₂ hc test hu hv hw final room hT margin hc1

#print axioms positive_germ_inputs
#print axioms germ_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinGerms
