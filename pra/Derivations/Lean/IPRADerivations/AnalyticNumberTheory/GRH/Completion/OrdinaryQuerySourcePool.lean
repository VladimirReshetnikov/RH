import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedPool

/-! # One polynomial column per source address

Apply the integral coordinate matrix to the library before signing.
The address in the original collection depends on the selected column,
the class of the translated lift and the support index. The remaining
approximation is for the full source sum at the actual sample. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 109000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Analysis.GaussianUnitProductApproximation (precision)
open LeanProofs.IPRA.Analysis.RationalConstantEvaluation (evaluated)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (prefixAddresses)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrincipalSlots (groupSize)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLatticeSample (limit)
open TerminalLiftBranchCost (sourceLibrary sourceRows sourcePrecision)
open TerminalLiftCredit (adjusted)
open TerminalLiftResidual (close)

variable {M : PRAModel} {z : M.V} (y : PoolSide) (q : Request)

def fromSums (K m : PTm 1) : PoolSide :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  {y with values := sourceLibrary S cutoffCoordinate t K y.values m}

def sumEstimates (M : PRAModel) (z : M.V) (w : OrbitWitness)
    (B K L b : PTm 1) (f : Frame) (F μ T J G V : PTm 1) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant S
  let d := w.frame.trace
  let x : PTm 1 := var 0
  let p := adjusted S cutoffCoordinate t B D K L
  let r := w.selectedRank S t D
  let v := monus d.columns r
  let R := y.fromSums q d.coordinates d.degree
  let Y := R.withScalar q F J d.degree
  let A := (Y.table d r F μ).packets x d r
  let P := framed (y.program w S t B D K L) f x b
  let δ := precision (limit F d.degree R.values) (columnPrecision q B K L v d)
  let N := sourceRows S cutoffCoordinate t
  let E := sourcePrecision S cutoffCoordinate t d.coordinates δ
  (∀ j, lt j r ∈ theory M z → lt (entry G j) (groupSize x) ∈ theory M z) ∧
  le (d.support*(two*limit F d.degree y.weights)) (pw two p.Y) ∈ theory M z ∧
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h (rowCount b x) ∈ theory M z →
    ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ a, lt a d.support ∈ theory M z →
      let Z := sourceSum S t B D K L v P.program d A T (cell A h j) i j h τ a
      let index := responseClass b x b G h j τ
      let k := entry (entry (entry V j) index) a
      lt index (liftCount b x) ∈ theory M z →
      lt k (length y.values) ∈ theory M z ∧
      close (evaluated (entry y.values k) N d.degree (entry d.generator i)) Z N zero zero one E ∈ theory M z

theorem unsigned_of_sums (w : OrbitWitness) (B K L b : PTm 1) (f : Frame) (F μ T J G V : PTm 1)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (coords : w.frame.trace.coordinates = targetCount q)
    (checks : y.sumEstimates q M z w B K L b f F μ T J G V) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let d := w.frame.trace
    let r := w.selectedRank S t D
    let R := y.fromSums q d.coordinates d.degree
    R.unsignedEstimates q M z w B K L b f F μ T J G
      (prefixAddresses V r (liftCount b (var 0)) d.support d.coordinates) := by
  intro S t D d r R
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨shifts,paid,?_⟩
  intro i hi j hj h hh τ hτ a ha l hl C index k low
  obtain ⟨hg,dist⟩ := near i hi j hj h hh τ hτ a ha low
  let Y := R.withScalar q F J d.degree
  let A := (Y.table d r F μ).packets (var 0) d r
  let P := framed (y.program w S t B D K L) f (var 0) b
  exact unsigned_of_sum q B K L (monus d.columns r) d P.program A T (cell A h j) i j h τ a l
    F y.values V r (liftCount b (var 0)) index guard hB coords hi hj low ha hl hg dist

#print axioms unsigned_of_sums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
