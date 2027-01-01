import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryRank

/-! # Completing a primary sample using the square tests

Compute the supplementary choices from the primary matrix at one
chosen observation. The square tests for these choices supply the
needed address bounds, even when the tests use a different mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 116000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (move_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalRankNullityCriterion renaming rank → matrixRank
open GaussianRationalRankRowBound (rank_le_rows)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V}

namespace ColumnChoices

theorem range_of_pivots (u : ColumnChoices) (q : Request) (b X B v m r : PTm 1) (d : TraceData 1)
    (y : PoolSide) (hr : le r d.columns ∈ theory M z) (hv : le r v ∈ theory M z)
    (range : (u.pivots q b X B v m r).inRange b r d y M z) : u.inRange b r d y M z := by
  intro j h t a l sel hh ht ha hl c
  let p := u.pivots q b X B v m r
  ipra_derive [sel,hr,hv,bound := range j h t a l sel hh ht ha hl]
  have shift := u.pivot_prefix q b X B v m r (le_trans sel hv) (le_trans sel hr) sel
  have e : _ ⊢[PRAAx] responseClass b (var 0) b (p.translations d.columns) h j t ≐ c :=
    congrInst2 _ (move_congr false _ _ _ _ t shift) (.eqRefl _)
  have idx := entry_congr (entry_congr (.eqRefl (entry u.addresses j)) e) (.eqRefl a)
  exact lt_congr (congrAdd (congrMul idx (.eqRefl _)) (.eqRefl _)) (.eqRefl _) bound

end ColumnChoices

namespace PoolPlan

open ColumnChoices (candidates)

variable (p : PoolPlan) (b J μ i : PTm 1) (f : Frame) (y : PoolSide) (u : ColumnChoices)

def squareSide (q : Request) :=
  let Y := (y.fromSquares q b f (succ p.degreeIndex)).fromMatrices q b f (p.initial q b)
  p.edgeSide q b f Y

theorem square_rank (extra refinement H : PTm 1) (gen : Generated M z)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (hi : lt i (succ p.degreeIndex) ∈ theory M z) :
    let q := rankRequest
    let d := p.rows q b
    let r := p.rank q b
    let R := d.rows*d.classes
    let Y := p.squareSide b f y q
    let X := u.primaryReference q b r p.polynomial J μ i d Y
    let B := candidates q b d.rows
    let w := u.pivots q b X B R r r
    let T := u.pivotReference q b X B R r r p.polynomial J μ i d Y
    (matrixRank X R r ≐ r) ∈ theory M z →
    p.squareTest q b J extra refinement f y (w.translations d.columns)
      (w.addressRows b r d.columns d.coordinates H) M z →
    (matrixRank T R d.columns ≐ d.columns) ∈ theory M z := by
  intro q d r R Y X B w T full checks
  have guard := hx.rank_supply
  have fit : le r d.columns ∈ theory M z := of_derivation (ipra_uses [guard])
    (framed_lift_ranks q p.grid p.powerIndex p.degreeIndex zero (p.profile q b)
      (le_add_left _ _)).andE₁.andE₂.andE₂.andE₂.andE₁
  have hv := ipra_fact [full] => le_congr full (.eqRefl _) (rank_le_rows X R r)
  refine u.extend_primary p b p.polynomial J μ i Y gen hx cover hi
    (u.range_of_pivots q b X B R r r d Y fit hv ?_) full
  let W := (y.fromSquares q b f (succ p.degreeIndex)).fromMatrices q b f (p.initial q b)
  dsimp only [squareTest] at checks
  exact p.primary_range q b J extra refinement f W w H hx cover fit checks

#print axioms ColumnChoices.range_of_pivots
#print axioms square_rank

end PoolPlan
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
