import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisFull
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryActivePrimary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryReference

/-! # Extending an independent primary sample to the entire orbit

Start with the primary matrix at its own width. If it has full
column rank then none of its columns moves in the pivot order.
Consequently the pivot choices made from it give a full reference
matrix on the original rows. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 110000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadColumnBasis (position_of_full_rank)

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (p : PoolPlan)
  (b F J μ i : PTm 1) (y : PoolSide)

theorem extend_primary (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (hi : lt i (succ p.degreeIndex) ∈ theory M z) :
    let q := rankRequest
    let d := p.rows q b
    let r := p.rank q b
    let X := u.primaryReference q b r F J μ i d y
    let R := d.rows*d.classes
    let T := u.pivotReference q b X (candidates q b d.rows) R r r F J μ i d y
    u.inRange b r d y M z → (rank X R r ≐ r) ∈ theory M z →
    (rank T R d.columns ≐ d.columns) ∈ theory M z := by
  intro q d r X R T bound full
  let B := candidates q b d.rows
  have guard := hx.rank_supply
  have fit : le r d.columns ∈ theory M z := of_derivation (ipra_uses [guard])
    (framed_lift_ranks q p.grid p.powerIndex p.degreeIndex zero (p.profile q b)
      (le_add_left _ _)).andE₁.andE₂.andE₂.andE₂.andE₁
  refine u.rank_from_primary p b X r F J μ i y gen hx cover hi full ?_
  intro h l j hh hl _hj sel
  have hv := ipra_fact [full,sel] =>
    lt_of_lt_of_le sel (le_congr full (.eqRefl _) (rank_le_rows X R r))
  have read := u.primary_reference_at q b X B R r r F J μ i d y gen hx cover rfl bound hi hh hl fit hv sel
  ipra_derive [read,full,sel]
  have pos := position_of_full_rank X B R r (candidateCount q b) j full sel
  exact recode_congr (read.eqTrans (cell_congr (.eqRefl _) (.eqRefl _) pos.eqSymm))

#print axioms extend_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
