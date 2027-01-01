import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSourceLibrary
import IPRADerivations.Foundations.SequenceRowMajorAddresses

/-! # Recovering all marked coordinates from an approximation of the source sum

The address of a source column is independent of its output coordinate.
Expand it into consecutive polynomial addresses using the target count. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 93000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (addresses address_at)
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianIntegerCells (integerRect)
open GaussianRationalMetric (distanceBounded)
open GaussianUnitProductApproximation (precision positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RationalConstantEvaluation (evaluated library_index)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSample (limit)
open TerminalLiftBranchCost (sourceTransform sourceTransform_integer sourceRows sourceLibrary sourcePrecision
  source_library_close unsignedCoordinates pairedTarget slots response_positive)
open TerminalLiftKernel (Program)
open TerminalLiftResidual (close)
open TerminalReferenceGram (count)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (q : Request) (B K L v : PTm 1) (d : TraceData 1)

def targetCount :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  count (pairedTarget S cutoffCoordinate t) (slots S cutoffCoordinate t)

theorem unsigned_of_sum (P : Program) (A T U i j h τ a l F H V n m c : PTm 1)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (coords : d.coordinates = targetCount q)
    (hi : lt i d.degree ∈ theory M z) (hj : lt j n ∈ theory M z)
    (hc : lt c m ∈ theory M z) (ha : lt a d.support ∈ theory M z) (hl : lt l d.coordinates ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let x := cutoffCoordinate
    let D := fieldDiscriminant S
    let R := sourceLibrary S x t d.coordinates H d.degree
    let δ := precision (limit F d.degree R) (columnPrecision q B K L v d)
    let Z := sourceSum S t B D K L v P d A T U i j h τ a
    let C := sourceColumn S t B D K L v P d A T U i j h τ a
    let g := entry (entry (entry V j) c) a
    let k := cell (entry (entry (addresses V n m d.support d.coordinates) j) c) a l
    lt g (length H) ∈ theory M z →
    close (evaluated (entry H g) (sourceRows S x t) d.degree (entry d.generator i)) Z
      (sourceRows S x t) zero zero one (sourcePrecision S x t d.coordinates δ) ∈ theory M z →
    lt k (length R) ∈ theory M z ∧
      distanceBounded (value (entry R k) d.degree (entry d.generator i))
        (cell (unsignedCoordinates S x t C d.coordinates) l zero) one δ ∈ theory M z := by
  intro S t x D R δ Z C g k hg near
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have large : [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) supply.andE₂.andE₂)
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  apply mem_and_iff.mp
  ipra_derive [src := get (q.supply_sources q.tailOrder),big := get large,hB,hi,hj,hc,ha,hl,hg,near]
  have pos := response_positive S x t B D K L v d.rows src.andE₁ src.andE₂ big hB
  have hd : _ ⊢[PRAAx] le one δ := positive _ (Common.one_le_mul _ _ (Common.one_le_succ _) pos)
  have hA := sourceTransform_integer S x t src.andE₁ src.andE₂ big
  change _ ⊢[PRAAx] integerRect (sourceTransform S x t (targetCount q)) (targetCount q) (sourceRows S x t) at hA
  rw [← coords] at hA
  have addr := address_at V n m d.support d.coordinates j c a l hj hc ha hl
  unfold k
  ipra_rw [addr] using [subst_entry,subst_value]
  exact .andI (library_index _ _ _ hg hl)
    (source_library_close S x t d.coordinates H d.degree _ Z g l δ
      (le_trans (Common.one_le_succ _) hi) hd hA hg hl near)

#print axioms unsigned_of_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
