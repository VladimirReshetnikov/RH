import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedColumn

/-! # Using unsigned response polynomials for an ordinary query

Multiply the lifted responses by the scalar polynomial, then append
the separate polynomials for the auxiliary columns. Their addresses
start just past the signed products. The weights are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 104000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded subst_distanceBounded)
open LeanProofs.IPRA.Analysis.RationalMonicProductList (products_length)
open LeanProofs.IPRA.Analysis.GaussianUnitProductApproximation (precision)
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append_left append_right append_length add_lt_left)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrincipalSlots (groupSize)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSample (limit polynomial subst_polynomial for_index)
open TerminalLatticeSource (observed)
open TerminalLiftBranchCost (signedLibrary signedMesh signReader unsignedCoordinates)
open TerminalLiftCredit (adjusted)

variable {M : PRAModel} {z : M.V} (y : PoolSide) (q : Request)

def signedValues (F J m : PTm 1) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  signedLibrary S cutoffCoordinate t (fieldDiscriminant S) F J m y.values

def withScalar (F J m : PTm 1) : PoolSide :=
  {y with
    sign := signReader J m
    values := Foundations.SequenceComposition.append (y.signedValues q F J m) y.supplement}

theorem signed_length {Γ : List (Fm PTm 1)} (F J m : PTm 1) :
    Γ ⊢[PRAAx] length (y.signedValues q F J m) ≐ length y.values :=
  products_length _ _ _ _

theorem selected_polynomial {Γ : List (Fm PTm 1)} (F J m k : PTm 1)
    (hk : Γ ⊢[PRAAx] lt k (length y.values)) :
    Γ ⊢[PRAAx] polynomial (y.withScalar q F J m).values k ≐ polynomial (y.signedValues q F J m) k := by
  have h := le_congr (.eqRefl _) (y.signed_length q F J m).eqSymm hk
  have i := le_congr (.eqRefl _) (append_length _ y.supplement).eqSymm (lt_of_lt_of_le h (le_add_right _ _))
  exact (for_index _ _ i).eqTrans ((append_left h).eqTrans (for_index _ _ h).eqSymm)

theorem auxiliary_polynomial {Γ : List (Fm PTm 1)} (F J m k : PTm 1)
    (hk : Γ ⊢[PRAAx] lt k (length y.supplement)) :
    Γ ⊢[PRAAx] polynomial (y.withScalar q F J m).values (length y.values+k) ≐ entry y.supplement k := by
  ipra_rw [← y.signed_length q F J m] using [subst_polynomial]
  let A := y.signedValues q F J m
  have i := le_congr (.eqRefl _) (append_length A y.supplement).eqSymm (add_lt_left (length A) hk)
  exact (for_index _ _ i).eqTrans (append_right hk)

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
  have signed := signed_of_unsigned q B K L v d P.program A T (cell A h j) i j h τ a l F J y.values μ k
    hN guard hB rank square gen hi hl hk fine dist
  ipra_derive [hk,signed]
  ipra_rw [y.selected_polynomial q F J d.degree k hk] using [subst_distanceBounded,subst_value]
  exact signed

#print axioms signed_length
#print axioms selected_polynomial
#print axioms auxiliary_polynomial
#print axioms estimates_of_unsigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
