import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectionGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassKronecker

/-! # The full family of supplementary columns

The class varies slowly and the increasing polynomial varies quickly.
The product table is fixed before any selection. The sampling program
reads the actual column of this table at each supplementary pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrincipalSlots (groupSize)
open SpreadColumnBasis (secondary secondary_column)
open SpreadColumnBasis.Short (increasing)
open SpreadNeighborKronecker (kron read_pair)
open TerminalGeneratorSide (reference)
open TerminalLiftBranchCost (pairedTarget slots targetWidth)
open TerminalReferenceGram (count)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request) (b : PTm 1)

def candidates (w : PTm 1) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let Y := increasing (pairedTarget S cutoffCoordinate t) (slots S cutoffCoordinate t)
  kron (projectionGrid b) Y (rowCount b (var 0)) w (liftCount b (var 0)) (generatorCount q)

def candidateCount := generatorCount q * liftCount b (var 0)

theorem candidate_at {w h l j : PTm 1} (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (hl : lt l w ∈ theory M z)
    (hj : lt j (candidateCount q b) ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let Y := increasing (pairedTarget S cutoffCoordinate t) (slots S cutoffCoordinate t)
    let s := generatorCount q
    (cell (candidates q b w) (w*h+l) j ≐
      qmul (projectionEntry b h (quo j s)) (cell Y l (rem j s))) ∈ theory M z := by
  intro S t Y s
  have ha : lt (quo j s) (liftCount b (var 0)) ∈ theory M z := by
    ipra_derive [hj]
    exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le (Common.one_le_succ _)) hj
  ipra_derive [hh,hl,hj,e := projection_grid_at gen hx hh ha]
  exact (read_pair (projectionGrid b) Y hh hl hj).eqTrans (qmul_congr e (.eqRefl _))

variable (A B m r F J μ i : PTm 1) (d : TraceData 1) (y : PoolSide)

def pivotReference :=
  let v := u.pivots q b A B d.columns m r
  let Y := (v.install q b r d y).withScalar q F J d.degree
  let P := (Y.table d r F μ).packets (var 0) d r
  reference d.filling P d.degree i d.classes d.rows d.coordinates d.columns (groupSize (var 0)) d.support r

def targetShape :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := pairedTarget S cutoffCoordinate t
  let n := slots S cutoffCoordinate t
  d.classes = rowCount b (var 0) ∧ d.coordinates = count D n ∧
    d.rows = targetWidth S cutoffCoordinate t ∧ d.filling = TerminalReferenceGram.selected D n

theorem pivot_read {h l j : PTm 1} (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z)
    (hh : lt h d.classes ∈ theory M z) (hl : lt l d.rows ∈ theory M z)
    (hj : lt j d.columns ∈ theory M z) (ha : le r j ∈ theory M z)
    (hr : (rank A d.columns m ≐ r) ∈ theory M z) :
    let s := candidateCount q b
    (rank (transpose B d.columns s) s d.columns ≐ d.columns) ∈ theory M z →
    let t := secondary A B d.columns m s j
    let T := u.pivotReference q b A B m r F J μ i d y
    (cell T (d.rows*h+l) j ≐ cell (candidates q b d.rows) (d.rows*h+l) t) ∈ theory M z := by
  intro s full t T
  obtain ⟨classes,coords,rows,fill⟩ := dims
  have lo := ipra_fact [hr,ha] => le_congr hr.eqSymm (.eqRefl _) ha
  have ht : lt t s ∈ theory M z :=
    ipra_fact [full,lo,hj] => (secondary_column A B d.columns m s j full lo hj).andE₂
  let v := u.pivots q b A B d.columns m r
  have read := v.reference_entry q b r F J μ i h l j d y gen hx cover classes hm hi hh hl hj ha coords rows fill
  rw [classes] at hh
  obtain ⟨ec,ep⟩ := u.pivot_factors q b A B d.columns m r hx hh hj ha lo full
  ipra_derive [read,ec,ep,e := candidate_at q b gen hx hh hl ht]
  exact read.eqTrans ((qmul_congr ec (cell_congr (.eqRefl _) (.eqRefl _) ep)).eqTrans e.eqSymm)

#print axioms candidate_at
#print axioms pivot_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
