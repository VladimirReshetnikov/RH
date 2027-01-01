import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedValues

/-! # A polynomial table for one side of a framed lift

Choose two lists of polynomials in a common generator and address
them independently for the responses and weights. At the prescribed
mesh and heights it remains to approximate the signed coordinates
by the values of the response polynomials at the observed roots. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 92000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded)
open TerminalGeneratorReadback (value)
open TerminalLatticeSample (limit mesh polynomial)
open TerminalLatticeSource (integers observed)
open TerminalLiftBranchCost (coordinatePrecision markedTrace)
open TerminalLiftPayload.Family (responsePrecision)
open TerminalRateBudget (scale)
open TerminalThetaPolynomial (response)
open PrincipalSlots (groupSize)
open TerminalGainArchCofinal (level)
open TerminalLiftCredit (Samples adjusted)
open TerminalRateSchedule (price)
open TerminalTraceGram renaming Data → TraceData

open PrimeRemainderPairedSourceConfiguration renaming Inputs → SourceInputs
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLiftPayload (Family)

namespace TranslatedTable

structure PoolSide where
  values : PTm 1
  weights : PTm 1
  responses : PTm 1
  support : PTm 1
  samples : Samples
  classIndex : PTm 2
  copyIndex : PTm 2
  sign : PTm 2
  /-- Independent response polynomials appended after signing the lifted columns. -/
  supplement : PTm 1 := zero

namespace PoolSide

variable (y : PoolSide)

def height (F m : PTm 1) := limit F m y.values + limit F m y.weights

def stages (F m T : PTm 1) := mesh F m y.values T + mesh F m y.weights T

def table (d : TraceData 1) (r F μ : PTm 1) :=
  ofPool (var 0) d r F μ y.values y.weights y.responses y.support (limit F d.degree y.weights)

def program (w : OrbitWitness) (S : SourceInputs) (t B D K L : PTm 1) : Family :=
  let d := w.frame.trace
  let v := monus d.columns (w.selectedRank S t D)
  let s := TerminalLiftBranchCost.projected S cutoffCoordinate t B D K L v y.sign w.sourceWidth d.rows emptyProgram
  sampledFamily w S t D D y.samples s y.classIndex y.copyIndex

def estimates (M : PRAModel) (z : M.V) (w : OrbitWitness) (S : SourceInputs)
    (t B D K L b : PTm 1) (f : Frame) (F μ T : PTm 1) :=
  let d := w.frame.trace
  let x : PTm 1 := var 0
  let p := adjusted S cutoffCoordinate t B D K L
  let r := w.selectedRank S t D
  let v := monus d.columns r
  let A := (y.table d r F μ).packets x d r
  let P := framed (y.program w S t B D K L) f x b
  let δ := coordinatePrecision d (responsePrecision d.rows (scale p.H v) (p.input v) (p.output v))
  le (d.support*(two*limit F d.degree y.weights)) (pw two p.Y) ∈ theory M z ∧
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
    ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ a, lt a d.support ∈ theory M z →
    ∀ l, lt l d.coordinates ∈ theory M z →
      let C := signedColumn S t B D K L v y.sign P.program d A T (cell A h j) i j h τ a
      let address := cell (response (cell y.responses h j) τ) a l
      distanceBounded (value (polynomial y.values address) d.degree (entry d.generator i))
        (cell C l zero) one δ ∈ theory M z

theorem verified {M : PRAModel} {z : M.V} (q : Request) (m n e L : PTm 1) (d : TraceData 1)
    (F μ H demand N b T : PTm 1) (f : Frame)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (int : integers F (succ e) ∈ theory M z) (rank : TerminalEulerRank.test F (succ e) ∈ theory M z)
    (ht : le one T ∈ theory M z)
    (fine : le (y.stages F (succ e) T) μ ∈ theory M z)
    (cap : le (y.height F (succ e)) H ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let base := {d with generator := observed F (succ e) μ}
    let out := markedTrace S cutoffCoordinate t base
    let w := framedOrbit q m n e L out
    let fee := price S cutoffCoordinate t (succ m) (level S cutoffCoordinate t D) D demand N
    let d := w.frame.trace
    let x : PTm 1 := var 0
    let p := adjusted S cutoffCoordinate t (succ m) D fee.mesh fee.horizon
    let r := w.selectedRank S t D
    let a := y.table d r F μ
    let P := y.program w S t (succ m) D fee.mesh fee.horizon
    y.estimates M z w S t (succ m) D fee.mesh fee.horizon b f F μ T →
    a.checks M z x d r T H p.Y ∧ a.responseTests M z x (framed P.single f x b) x p d r T := by
  intro S t D base out w fee d' x p r a P estimates
  obtain ⟨paid,near⟩ := estimates
  have hr : le r d'.columns ∈ theory M z := of_derivation (ipra_uses [guard])
    (framed_lift_ranks q m n e L out hN).andE₁.andE₂.andE₂.andE₂.andE₁
  have hm : le one d'.degree ∈ theory M z := of_derivation .nil (Common.one_le_succ e)
  let B := limit F d'.degree y.weights
  constructor
  · refine checks_of_pool x d' r F μ y.values y.weights y.responses y.support B T H p.Y
      hm int rank ht ?_ ?_ ?_ (of_derivation .nil (le_refl _)) ?_ paid
    · exact ipra_fact [fine] => le_trans (le_add_right _ _) fine
    · exact ipra_fact [fine] => le_trans (le_add_left _ _) fine
    · exact ipra_fact [cap] => le_trans (le_add_right _ _) cap
    · exact ipra_fact [cap] => le_trans (le_add_left _ _) cap
  refine framed_responses_of_close q m n e L base a demand N b T y.samples y.classIndex y.copyIndex
    y.sign f gen hx occupied hN guard ?_
  intro i hi j hj h hh τ hτ k hk
  let v := monus d'.columns r
  let A := a.packets x d' r
  let C := signedColumn S t (succ m) D fee.mesh fee.horizon v y.sign (framed P f x b).program
    d' A T (cell A h j) i j h τ k
  let δ := coordinatePrecision d' (responsePrecision d'.rows (scale p.H v) (p.input v) (p.output v))
  exact close_of_pool x d' r F μ y.values y.weights y.responses y.support B C δ gen hi hh hr hj hτ hk
    (near i hi j hj h hh τ hτ k hk)

#print axioms verified

end PoolSide
end TranslatedTable
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
