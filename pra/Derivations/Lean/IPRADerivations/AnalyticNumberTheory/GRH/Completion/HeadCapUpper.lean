import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundHeaded

/-!
# The one-sided bound at the last centre with the explicit bound of the negative half of the head

Notation of `PositivityBoundHeaded` and `HeadCapRows`: the head of the continuation is
`wp = headPosWeight g s₀ c T P`, `wm = headNegWeight g s₀ c T P`, `ap = am = headArgument g s₀ c T P`,
`Nh = headCount g s₀` (`Nh(x) = b·L`, `b = 2^v`, `L = blockFloor g s₀`), `r = nodeExp g s₀`,
`Cm = headCap g s₀ x = 2·(r + 1) + 8 + C(x)`, `C(x) = NodeJoinCap.centreCap s₀ x`.

* `capped_centre_upper`: **`PositivityBoundHeaded.headed_centre_upper` for the head of the
  continuation, with the head hypotheses `posW`, `posA`, `hWd`, `rowsW`, `rowsA` discharged**:

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Bc + Nh·(Cm·Kc)/b)·kv/kl`,

  i.e. `Wn = Cm·Kc`, `Wd = b`, `Aarg = u·(r + 1)`, where `Kc` is a cap of the kernel on the node
  range of the head at the last stage datum `(T', x)`.

Hypotheses of `capped_centre_upper` (none proved here): those of `headed_centre_upper` except the five
head hypotheses, and in their place
* `hExt`: `L(x) + 1 ≤ externalCutoff(s₀)(x)` (a free field of the configuration `s₀`, see
  `HeadCapHorizon`, `HeadCapRange`);
* `kcap`: `|κ_i(T', x)| ≤ Kc` at every node `i < b·L` of the head
  (`DensityUpperMass.kernelCap` of the kernel grid `anchoredStage (headGrid g s₀ c T P) 0`);
  `HeadCapRows.head_kernel_cap` gives it with `Kc = 4` from the kernel guard of the head nodes, which
  is not paid in the tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open BlockNodesGuard (blockFloor)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open AnchoredChainGrid (anchoredStage)
open DensityUpperMass (kernelCap)
open NodeSourceWindow (fixedGrid)
open NodeJoinGrid (nodeExp)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius)
open PoleSumStage (polarProgram)
open PoleSumAnchor (anchorFamily)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermNodes (headGrid headPosWeight headNegWeight headArgument headCount)
open HeadGermCentre (lastDegree)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen cont_head_positive headed_centre_upper)
open HeadCapRange (headCap)
open HeadCapRows (head_neg_rows head_arg_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The one-sided bound of the untwisted root sum at the last centre of the headed continuation,
with the explicit bound `b·L·(Cm·Kc)/b` of the negative half of the head.** -/
theorem capped_centre_upper (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc kl kv Bcn Bcd : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀)
      (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M) (nodeWindow g s₀ c T P x) x)
    -- (ii) the stages and the starting agreement
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram)
      (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
      (headArgument g s₀ c T P) (headCount g s₀) (anchorFamily κa lam) (constantCap c) (contSlack g c)
      Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
            (nodeStageOne g c T P x) x)
          (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 (headCount g s₀) x)
            (pairT (succ zero) x))
          (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 (headCount g s₀) x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κa lam) (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le
      (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le
      (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    -- the caps of the two factors at the last stage
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capFT : Γ ⊢[PRAAx] diskCap
      (headedTable
        (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
          (scalarAt P x) x)
        (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x))
        (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one)
    (capHT : Γ ⊢[PRAAx] diskCap (inst3 (anchorFamily κa lam) (scalarAt T x) (scalarAt P x) x)
      R one AhT one)
    -- the head at the last stage: the external cutoff and the kernel cap of the head nodes
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (kcap : Γ ⊢[PRAAx] kernelCap (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x) Kc)
    -- the anchor value at the last stage
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamPos : Γ ⊢[PRAAx] positive (inst3 lam (scalarAt T x) (scalarAt P x) x))
    (lamLower : Γ ⊢[PRAAx] lower (inst3 lam (scalarAt T x) (scalarAt P x) x) ll ld)
    -- the germ at the last centre
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hcan : Γ ⊢[PRAAx] canonical (inst2 ctr (scalarAt T x) x))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x)))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU0 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst1 r0 x) e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (inst1 r0 x) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr (scalarAt T x) x) (chartOne (inst1 r0 x))) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) κ f
        (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))) Bcn Bcd)
    (weightPos : Γ ⊢[PRAAx] positive
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))))
    (weightLower : Γ ⊢[PRAAx] lower
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))) kl kv) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x) ll ld
        (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)) (nodeDen g x)
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) kv Bcn Bcd)
      (upperDen (headedErrorDen T P x) ll (nodeDen g x) (e*pw J (succ (lastDegree T P x))) kl Bcd) :=
  headed_centre_upper g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa ctr lam
    (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
    (headArgument g s₀ c T P) (headCount g s₀) x Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld
    (scalarAt g.shiftNumerator x*succ (scalarAt (nodeExp g s₀) x)) (headCap g s₀ x*Kc) (nodeDen g x)
    kl kv Bcn Bcd srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw final room hT margin hc1
    hR capFT capHT
    (cont_head_positive g s₀ c T P (scalarAt T x) x srcF clock hv).andE₁
    (cont_head_positive g s₀ c T P (scalarAt T x) x srcF clock hv).andE₂
    (unit_positive _)
    (head_neg_rows g s₀ c T P (scalarAt T x) x Kc srcF clock hExt kcap)
    (head_arg_rows g s₀ c T P (scalarAt T x) x hv)
    hll hld lamPos lamLower he hF hJ hcan far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1
    hkl hkv hBc explicitPart weightPos weightLower

#print axioms capped_centre_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapUpper
