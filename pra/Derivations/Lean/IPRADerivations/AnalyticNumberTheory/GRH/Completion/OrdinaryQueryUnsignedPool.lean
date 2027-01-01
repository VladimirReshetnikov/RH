import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedColumn

/-! # Using unsigned response polynomials for an ordinary query

Replace each response by its product with the scalar polynomial.
The address table and weights are unchanged. In particular, the sample
program and packet data in the remaining test are those of the signed plan. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 104000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded)
open LeanProofs.IPRA.Analysis.GaussianUnitProductApproximation (precision)
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrincipalSlots (groupSize)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalGeneratorReadback (value)
open TerminalLatticeSample (limit)
open TerminalLatticeSource (observed)
open TerminalLiftBranchCost (signedLibrary signedMesh signReader unsignedCoordinates)
open TerminalLiftCredit (adjusted)

variable {M : PRAModel} {z : M.V} (y : PoolSide) (q : Request)

def withScalar (F J m : PTm 1) : PoolSide :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  {y with
    sign := signReader J m
    values := signedLibrary S cutoffCoordinate t (fieldDiscriminant S) F J m y.values}

def signCost (F J m δ : PTm 1) :=
  let S := q.movingInputs
  signedMesh S cutoffCoordinate (movingOrder q.tailOrder) (fieldDiscriminant S) F J m y.values δ

def unsignedEstimates (M : PRAModel) (z : M.V) (w : OrbitWitness)
    (B K L b : PTm 1) (f : Frame) (F μ T J G V : PTm 1) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant S
  let d := w.frame.trace
  let x : PTm 1 := var 0
  let p := adjusted S cutoffCoordinate t B D K L
  let r := w.selectedRank S t D
  let v := monus d.columns r
  let Y := y.withScalar q F J d.degree
  let A := (Y.table d r F μ).packets x d r
  let P := framed (Y.program w S t B D K L) f x b
  let δ := columnPrecision q B K L v d
  (∀ j, lt j r ∈ theory M z → lt (entry G j) (groupSize x) ∈ theory M z) ∧
  le (d.support*(two*limit F d.degree y.weights)) (pw two p.Y) ∈ theory M z ∧
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h (rowCount b x) ∈ theory M z →
    ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ a, lt a d.support ∈ theory M z →
    ∀ l, lt l d.coordinates ∈ theory M z →
      let C := sourceColumn S t B D K L v P.program d A T (cell A h j) i j h τ a
      let index := responseClass b x b G h j τ
      let k := cell (entry (entry V j) index) a l
      lt index (liftCount b x) ∈ theory M z →
      lt k (length y.values) ∈ theory M z ∧
      distanceBounded (value (entry y.values k) d.degree (entry d.generator i))
        (cell (unsignedCoordinates S cutoffCoordinate t C d.coordinates) l zero)
        one (precision (limit F d.degree y.values) δ) ∈ theory M z

theorem estimates_of_unsigned (w : OrbitWitness) (B K L b : PTm 1) (f : Frame) (F μ T J G V : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (rank : TerminalEulerRank.test F w.frame.trace.degree ∈ theory M z)
    (square : imaginaryUnit F J w.frame.trace.degree ∈ theory M z)
    (gen : (w.frame.trace.generator ≐ observed F w.frame.trace.degree μ) ∈ theory M z)
    (checks : y.unsignedEstimates q M z w B K L b f F μ T J G V) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let d := w.frame.trace
    let v := monus d.columns (w.selectedRank S t D)
    let δ := columnPrecision q B K L v d
    let Y := y.withScalar q F J d.degree
    le (y.signCost q F J d.degree δ) μ ∈ theory M z →
    Y.liftEstimates M z w S t B D K L b f F μ T G V := by
  intro S t D d v δ Y fine
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨shifts,paid,?_⟩
  intro i hi j hj h hh τ hτ a ha l hl C index k low
  obtain ⟨hk,dist⟩ := near i hi j hj h hh τ hτ a ha l hl low
  let A := (Y.table d (w.selectedRank S t D) F μ).packets (var 0) d (w.selectedRank S t D)
  let P := framed (Y.program w S t B D K L) f (var 0) b
  exact signed_of_unsigned q B K L v d P.program A T (cell A h j) i j h τ a l F J y.values μ k
    hN guard hB rank square gen hi hl hk fine dist

#print axioms estimates_of_unsigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
