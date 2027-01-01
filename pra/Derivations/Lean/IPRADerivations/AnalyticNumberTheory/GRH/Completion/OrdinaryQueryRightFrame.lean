import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryColumnPlans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimarySquares

/-! # Completing the right side before testing the determinant

The right primary sample at one fixed mesh determines all supplementary
pivots on that side. Its completion can serve as the common reference
for the two sides. The square tests may use a later mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ColumnChoices (candidates)
open GaussianRationalRankNullityCriterion renaming rank → matrixRank
open GaussianRationalRowElimination (shape)
open GaussianRationalRankRowBound (rank_le_rows)
open OrdinaryMovingTrace (Frame)
open TerminalReferenceGram (reference_shape)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (b J μ i : PTm 1)
  (f : Frame) (u v : ColumnChoices)

def rightPrimary :=
  let q := rankRequest
  let d := a.rows q b
  let y := (a.compileSquares q b f).right
  v.primaryReference q b (a.rank q b) a.polynomial J μ i d y

def rightPivots :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let X := a.rightPrimary b J μ i f v
  v.pivots q b X (candidates q b d.rows) (d.rows*d.classes) r r

def rightFrame :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let X := a.rightPrimary b J μ i f v
  let y := (a.compileSquares q b f).right
  v.pivotReference q b X (candidates q b d.rows) (d.rows*d.classes) r r a.polynomial J μ i d y

private theorem checked_range (q : OrdinaryInvolutionQueryRule.Request) (y y' : PoolSide)
    (p : PoolPlan) (extra t H : PTm 1)
    (hd : p.rows q b = a.rows q b) (hr : p.rank q b = a.rank q b)
    (he : (p.squareSide b f y q).values = y'.values)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0)) :
    let d := a.rows q b
    let r := a.rank q b
    le r d.columns ∈ theory M z →
    p.squareTest q b J extra t f y (v.translations d.columns)
      (v.addressRows b r d.columns d.coordinates H) M z →
    v.inRange b r d y' M z := by
  dsimp only
  rw [← hd,← hr]
  intro fit tests
  dsimp only [squareTest] at tests
  let W := (y.fromSquares q b f (succ p.degreeIndex)).fromMatrices q b f (p.initial q b)
  have out := p.primary_range q b J extra t f W v H hx cover fit tests
  unfold ColumnChoices.inRange
  rw [← he]
  exact out

theorem rank_fits (hx : dominatesAt M z (var 0)) :
    le (a.rank rankRequest b) (a.rows rankRequest b).columns ∈ theory M z :=
  of_derivation (ipra_uses [hx.rank_supply])
    (framed_lift_ranks rankRequest a.grid a.powerIndex a.degreeIndex zero (a.profile rankRequest b)
      (le_add_left _ _)).andE₁.andE₂.andE₂.andE₂.andE₁

theorem right_frame_rank (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (hi : lt i (succ a.degreeIndex) ∈ theory M z) :
    let q := rankRequest
    let d := a.rows q b
    let r := a.rank q b
    let Y := a.rightFrame b J μ i f v
    let N := d.rows*d.classes
    (matrixRank (a.rightPrimary b J μ i f v) N r ≐ r) ∈ theory M z →
    a.squareChecks q b J f u (a.rightPivots b J μ i f v) M z →
    shape Y N d.columns ∈ theory M z ∧ (matrixRank Y N d.columns ≐ d.columns) ∈ theory M z := by
  intro q d r Y N full tests
  let w := a.rightPivots b J μ i f v
  let h := a.addressedSquares q b f u w
  let p := a.signedSquares q b f u w J
  let c := a.compileSquares q b f
  let X := a.rightPrimary b J μ i f v
  have fit := a.rank_fits b hx
  have hv := ipra_fact [full] => le_congr full (.eqRefl _) (rank_le_rows X N r)
  refine ⟨?_,v.extend_primary a b a.polynomial J μ i c.right gen hx cover hi ?_ full⟩
  · unfold Y rightFrame ColumnChoices.pivotReference
    exact of_derivation .nil (reference_shape _ _ _ _ _ _ _ _ _ _ _)
  · refine v.range_of_pivots q b X (candidates q b d.rows) N r r d c.right fit hv ?_
    obtain ⟨extra,refinement,_,right⟩ := tests
    let s := (h.fromSquares q b f).fromMatrices q b f
    let unsigned := h.compileSquares q b f
    let cost := p.edgeCost q b f s.left + p.edgeCost q b f s.right
    let t := p.signCost q b J unsigned.left + p.signCost q b J unsigned.right + (cost + refinement)
    refine checked_range a b J f w q h.right c.right p extra t (length c.right.values)
      ?_ ?_ ?_ hx cover fit right
    · simp only [p,signedSquares,rows,initial,profile,seed]
    · simp only [p,signedSquares,rank,initial,profile,seed]
    · simp only [squareSide,edgeSide,c,compileSquares,fromSums,fromPaths,fromEdges,fromMatrices,
        fromSquares,p,signedSquares,h,addressedSquares,withGenerators,onLifts,PoolSide.onLifts,
        rows,initial,profile,seed]
      rfl

#print axioms rank_fits
#print axioms right_frame_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
