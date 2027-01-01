import IPRADerivations.Analysis.Polynomials.Horner.RationalColumnSumBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjacentEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourcePool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelIndices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialSum

/-! # Adding the polynomial columns of actual framed paths

The number of paths is read from the class lists before the sample is
chosen. At positive final rank the initial dimension no longer matters.
The paired source therefore has exactly the rows needed by the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 98000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianUnitProductApproximation (precision positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalConstantEvaluation (evaluated subst_evaluated sumBank sumBank_length sumBank_at sumPrecision)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLiftBranchCost (last_width paired_source_count sourceRows sourcePrecision response_positive)
open TerminalLiftCredit (adjusted)
open TerminalLiftPayload.Family (info label_indices)
open TerminalLiftResidual (close subst_close productPrecision_pos)
open TerminalLiftTuple (count)
open TerminalRateBudget (scale)

def pathCount (f : Frame) (b : PTm 1) :=
  count (classRadix f b (var 0)) (var 0) (nearRank cutoffCoordinate)

namespace PoolSide

variable {M : PRAModel} {z : M.V} (y : PoolSide) (q : Request)

def fromPaths (b : PTm 1) (f : Frame) (m : PTm 1) : PoolSide :=
  let N := sourceRows q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
  {y with values := sumBank y.values (pathCount f b) N m}

theorem sum_at_address (w : OrbitWitness) (B K L b : PTm 1) (f : Frame)
    (A T U i j h τ a k H : PTm 1) (gen : Generated M z)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (hB : le one B ∈ theory M z) (hi : lt i w.frame.trace.degree ∈ theory M z)
    (hk : lt k (length y.values) ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let d := w.frame.trace
    let v := monus d.columns (w.selectedRank S t D)
    let Y := y.fromPaths q b f d.degree
    let P := (framed (y.program w S t B D K L) f (var 0) b).program
    let o := sourceInput S t B D K L v d A T U i j h τ a
    let N := sourceRows S cutoffCoordinate t
    let E := sourcePrecision S cutoffCoordinate t d.coordinates (precision H (columnPrecision q B K L v d))
    (∀ u, lt u (pathCount f b) ∈ theory M z →
      close (evaluated (entry (entry y.values k) u) N d.degree (entry d.generator i))
        (P.value o u (nearRank cutoffCoordinate)) N zero zero one (sumPrecision (pathCount f b) E) ∈ theory M z) →
    lt k (length Y.values) ∈ theory M z ∧
    close (evaluated (entry Y.values k) N d.degree (entry d.generator i))
      (P.sum o (nearRank cutoffCoordinate)) N zero zero one E ∈ theory M z := by
  intro S t D d v Y P o N E paths
  let x := cutoffCoordinate
  let p := adjusted S x t B D K L
  let J := scale p.H v
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have src := q.supply_sources q.tailOrder
  have big := q.supply_large q.tailOrder
  have width : (P.width o (nearRank x) ≐ N) ∈ theory M z := get
    ((last_width S x t B D K L w.sourceWidth τ a J (p.E*p.F) i j h U (info d A T (var 0))
      src.andE₁ (modulus_six q) big).eqTrans (paired_source_count S x t).eqSymm)
  have radix : (count P.radix o (nearRank x) ≐ pathCount f b) ∈ theory M z := get
    (label_indices (classRadix f b (var 0)) d A T τ a x J (p.E*p.F) p.y i j h U (var 0)
      (nearRank x) zero zero).andE₁
  have hm : le one d.degree ∈ theory M z := by
    ipra_derive [hi]
    exact le_trans (Common.one_le_succ _) hi
  have hd : le one E ∈ theory M z := by
    ipra_derive [src := get src,big := get big,hB]
    have pos := response_positive S x t B D K L v d.rows src.andE₁ src.andE₂ big hB
    exact productPrecision_pos _ _ _ (positive H (Common.one_le_mul _ _ (Common.one_le_succ _) pos))
  constructor
  · ipra_derive [hk]
    exact le_congr (.eqRefl _) (sumBank_length y.values (pathCount f b) N d.degree).eqSymm hk
  · have err := P.polynomial_sum o (nearRank x) (entry y.values k) (pathCount f b) N d.degree
      (entry d.generator i) E gen hm hd width radix paths
    ipra_derive [hk,err]
    change _ ⊢[PRAAx] close (evaluated (entry (sumBank y.values (pathCount f b) N d.degree) k) N d.degree
      (entry d.generator i)) (P.sum o (nearRank x)) N zero zero one E
    ipra_rw [sumBank_at _ _ _ _ _ hk] using [subst_close,subst_evaluated]
    exact err

#print axioms sum_at_address

end PoolSide

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
