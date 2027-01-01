import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryResponseAddresses

/-! # Feeding lift-class addresses to the polynomial sample test

The two sides may use different shifts and address libraries. At a
selected column read the address in the class of the product of the
observation's group element and that column's shift. The precision
and the signed column still use the full plan with these tables. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 108000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded subst_distanceBounded)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderPairedSourceConfiguration renaming Inputs → SourceInputs
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLiftCredit (adjusted)
open PrincipalSlots (groupSize)
open TerminalLatticeSample (limit polynomial subst_polynomial)
open TerminalLatticeSource (observed)
open TerminalLiftBranchCost (coordinatePrecision)
open TerminalLiftPayload.Family (responsePrecision)
open TerminalRateBudget (scale)

def PoolSide.onLifts (y : PoolSide) (b L V k : PTm 1) : PoolSide :=
  {y with responses := responseAddresses b (var 0) b L V k}

namespace PoolSide

variable {M : PRAModel} {z : M.V}

private theorem close_of_address {L i j m t u D : PTm 1} (e : (i ≐ j) ∈ theory M z)
    (near : distanceBounded (TerminalGeneratorReadback.value (polynomial L j) m t) u one D ∈ theory M z) :
    distanceBounded (TerminalGeneratorReadback.value (polynomial L i) m t) u one D ∈ theory M z := by
  ipra_derive [e,near]
  ipra_rw [e] using [subst_distanceBounded,TerminalGeneratorReadback.subst_value,subst_polynomial]
  exact near

def liftEstimates (y : PoolSide) (M : PRAModel) (z : M.V) (w : OrbitWitness) (S : SourceInputs)
    (t B D K L b : PTm 1) (f : Frame) (F μ T J V : PTm 1) :=
  let d := w.frame.trace
  let x : PTm 1 := var 0
  let p := adjusted S cutoffCoordinate t B D K L
  let r := w.selectedRank S t D
  let v := monus d.columns r
  let A := (y.table d r F μ).packets x d r
  let P := framed (y.program w S t B D K L) f x b
  let δ := coordinatePrecision d (responsePrecision d.rows (scale p.H v) (p.input v) (p.output v))
  (∀ j, lt j r ∈ theory M z → lt (entry J j) (groupSize x) ∈ theory M z) ∧
  le (d.support*(two*limit F d.degree y.weights)) (pw two p.Y) ∈ theory M z ∧
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h (rowCount b x) ∈ theory M z →
    ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ a, lt a d.support ∈ theory M z →
    ∀ l, lt l d.coordinates ∈ theory M z →
      let C := signedColumn S t B D K L v y.sign P.program d A T (cell A h j) i j h τ a
      let index := responseClass b x b J h j τ
      let address := cell (entry (entry V j) index) a l
      lt index (liftCount b x) ∈ theory M z →
      distanceBounded (TerminalGeneratorReadback.value (polynomial y.values address) d.degree (entry d.generator i))
        (cell C l zero) one δ ∈ theory M z

theorem estimates_of_lifts (y : PoolSide) (w : OrbitWitness) (S : SourceInputs)
    (t B D K L b : PTm 1) (f : Frame) (F μ T J V : PTm 1)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : w.frame.trace.classes = rowCount b (var 0))
    (addresses : y.responses = responseAddresses b (var 0) b J V w.frame.trace.columns)
    (hr : le (w.selectedRank S t D) w.frame.trace.columns ∈ theory M z)
    (checks : y.liftEstimates M z w S t B D K L b f F μ T J V) :
    y.estimates M z w S t B D K L b f F μ T := by
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨paid,?_⟩
  intro i hi j hj h hh τ hτ u hu l hl
  change lt h w.frame.trace.classes ∈ theory M z at hh
  rw [classes] at hh
  have hk := ipra_fact [hj,hr] => lt_of_lt_of_le hj hr
  have e := hx.response_address_selected (b := b) b J V u l hh hk (shifts j hj) hτ
  rw [← addresses] at e
  have low := hx.response_class_lt (L := J) (j := j) cover hh (shifts j hj) hτ
  exact close_of_address e (near i hi j hj h hh τ hτ u hu l hl low)

#print axioms close_of_address
#print axioms estimates_of_lifts

end PoolSide

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b : PTm 1)

def onLifts (L V L' V' : PTm 1) : PoolPlan :=
  let k := (a.rows q b).columns
  {a with left := a.left.onLifts b L V k, right := a.right.onLifts b L' V' k}

def liftTest (extra refinement : PTm 1) (M : PRAModel) (z : M.V) (f : Frame)
    (y : PoolSide) (L V : PTm 1) :=
  let S := q.movingInputs
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  y.liftEstimates M z w S (movingOrder q.tailOrder) (succ a.grid) (fieldDiscriminant S)
    c.mesh c.horizon b f a.polynomial μ (a.requested q b extra) L V

/-- The address equality is reflexive on either side of an `onLifts` plan.
Only shifts of the selected columns enter the signed-column test. -/
theorem test_of_lifts (extra refinement : PTm 1) (f : Frame) (y : PoolSide) (L V : PTm 1)
    (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0))
    (addresses : y.responses = responseAddresses b (var 0) b L V (a.rows q b).columns)
    (hr : le (a.rank q b) (a.rows q b).columns ∈ theory M z)
    (checks : a.liftTest q b extra refinement M z f y L V) :
    a.test q b extra refinement M z f y := by
  let S := q.movingInputs
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  exact y.estimates_of_lifts w S (movingOrder q.tailOrder) (succ a.grid) (fieldDiscriminant S)
    c.mesh c.horizon b f a.polynomial μ (a.requested q b extra) L V hx cover rfl addresses hr checks

#print axioms test_of_lifts

end PoolPlan
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
