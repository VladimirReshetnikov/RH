import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySquareEdges

/-! # The edge tests bound every primary address used in sampling

Only classes actually visited by the translations matter. The tests
bound the block index, the path and sum constructions preserve the
number of blocks, and the final library expands each block into its
individual coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (indicatorRows_prefix)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalConstantEvaluation (sumBank_length library_index)
open RationalMonicMatrixTerms (paths_length)
open TerminalLiftBranchCost (sourceRows)

variable {M : PRAModel} {z : M.V} (p : PoolPlan) (q : Request)
  (b J extra refinement : PTm 1) (f : Frame) (y : PoolSide) (u : ColumnChoices) (H : PTm 1)

def edgeSide :=
  let d := p.rows q b
  let X := y.fromEdges q b f p.polynomial d.degree
  (X.fromPaths q b f d.degree).fromSums q d.coordinates d.degree

theorem primary_range (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    {check : TerminalLiftKernel.Program → PTm 1 → PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop} :
    let d := p.rows q b
    let r := p.rank q b
    le r d.columns ∈ theory M z →
    p.edgeInputs q b J extra refinement f y (u.translations d.columns)
      (u.addressRows b r d.columns d.coordinates H) M z check →
    u.inRange b r d (p.edgeSide q b f y) M z := by
  intro d r fit tests j h t a l sel hh ht ha hl
  let G := u.translations d.columns
  let c := responseClass b (var 0) b G h j t
  let m := d.degree
  let N := sourceRows q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
  let X := y.fromEdges q b f p.polynomial m
  have hj := ipra_fact [sel,fit] => le_trans sel fit
  have low := hx.response_class_lt cover hh (tests.1 j sel) ht
  have hi : lt zero d.degree ∈ theory M z := of_derivation .nil (Common.one_le_succ p.degreeIndex)
  have bound := (tests.2.2 zero hi j sel h hh t ht a ha low).1
  ipra_derive [hj,sel,hl,bound]
  have e := indicatorRows_prefix u.addresses u.classes r d.columns (liftCount b (var 0))
    d.coordinates H j hj sel
  have entry := entry_congr (entry_congr e (.eqRefl c)) (.eqRefl a)
  exact library_index _ _ _ (lt_congr entry
    ((sumBank_length X.values (pathCount f b) N m).eqTrans
      (paths_length p.polynomial m (widths q) (nearRank cutoffCoordinate) y.values (pathCount f b))).eqSymm bound) hl

#print axioms primary_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
