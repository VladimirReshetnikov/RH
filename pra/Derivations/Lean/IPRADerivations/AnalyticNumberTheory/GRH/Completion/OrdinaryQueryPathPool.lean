import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPathSums

/-! # Source libraries indexed by lift paths

Each address stores one list of polynomial columns. Its position is
preserved by summation. The sampled observation may vary with the
generator label, while the whole polynomial list stays fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 109000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Analysis.GaussianUnitProductApproximation (precision)
open LeanProofs.IPRA.Analysis.RationalConstantEvaluation (evaluated sumPrecision)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrincipalSlots (groupSize)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLatticeSample (limit)
open TerminalLiftBranchCost (sourceRows sourcePrecision)
open TerminalLiftCredit (adjusted)
open TerminalLiftResidual (close)

variable {M : PRAModel} {z : M.V} (y : PoolSide) (q : Request)

def pathEstimates (M : PRAModel) (z : M.V) (w : OrbitWitness)
    (B K L b : PTm 1) (f : Frame) (F μ T J G V : PTm 1) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant S
  let d := w.frame.trace
  let x : PTm 1 := var 0
  let p := adjusted S cutoffCoordinate t B D K L
  let r := w.selectedRank S t D
  let v := monus d.columns r
  let R := (y.fromPaths q b f d.degree).fromSums q d.coordinates d.degree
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
      let o := sourceInput S t B D K L v d A T (cell A h j) i j h τ a
      let index := responseClass b x b G h j τ
      let k := entry (entry (entry V j) index) a
      lt index (liftCount b x) ∈ theory M z →
      lt k (length y.values) ∈ theory M z ∧
      ∀ u, lt u (pathCount f b) ∈ theory M z →
        close (evaluated (entry (entry y.values k) u) N d.degree (entry d.generator i))
          (P.program.value o u (nearRank cutoffCoordinate)) N zero zero one (sumPrecision (pathCount f b) E)
          ∈ theory M z

theorem sums_of_paths (w : OrbitWitness) (B K L b : PTm 1) (f : Frame) (F μ T J G V : PTm 1)
    (gen : Generated M z) (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (checks : y.pathEstimates q M z w B K L b f F μ T J G V) :
    (y.fromPaths q b f w.frame.trace.degree).sumEstimates q M z w B K L b f F μ T J G V := by
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨shifts,paid,?_⟩
  intro i hi j hj h hh τ hτ a ha Z index k low
  obtain ⟨hk,paths⟩ := near i hi j hj h hh τ hτ a ha low
  let S := q.movingInputs
  let d := w.frame.trace
  let r := w.selectedRank S (movingOrder q.tailOrder) (fieldDiscriminant S)
  let R := (y.fromPaths q b f d.degree).fromSums q d.coordinates d.degree
  let A := ((R.withScalar q F J d.degree).table d r F μ).packets (var 0) d r
  exact y.sum_at_address q w B K L b f A T (cell A h j) i j h τ a k
    (limit F d.degree R.values) gen guard hB hi hk paths

#print axioms sums_of_paths

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
