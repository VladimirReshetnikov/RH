import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCandidateBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassSumReal

/-! # Exact agreement of the supplementary columns

The two sides can have different primary addresses and translations.
Install their supplementary columns from the same pivots. Both factors
of each such entry are real and independent of the label and mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalSyntheticDivision (qmul_congr)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadColumnBasis.Short (increasing)
open TerminalCrossStack (adjust)
open TerminalLiftBranchCost (pairedTarget slots paired_target_count)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u v : ColumnChoices) (q : Request)

private theorem fixed_coefficient {Γ : List (Fm PTm 1)} (k l j : PTm 1)
    (hl : Γ ⊢[PRAAx] lt l (TerminalLiftBranchCost.targetWidth q.movingInputs
      cutoffCoordinate (movingOrder q.tailOrder))) (hj : Γ ⊢[PRAAx] lt j k) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let P := increasing (pairedTarget S cutoffCoordinate t) (slots S cutoffCoordinate t)
    let c := cell P l (entry (u.picks q k) j)
    Γ ⊢[PRAAx] point c ≐ c := by
  intro S t P c
  have row := lt_congr (.eqRefl _) (paired_target_count S cutoffCoordinate t).eqSymm hl
  exact GaussianIntegerCell.isIntCell_point
    (GaussianIntegerCells.integerRect_at
      (GaussianFillingAction.coefficient_table_integer _ _ _ _ _) row (u.pick_lt q hj))

theorem auxiliary_agreement (left : Bool) (b A B N m r F J μ ν i t : PTm 1)
    (d : TraceData 1) (y y' : PoolSide) {h l j : PTm 1}
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z)
    (ht : lt t d.degree ∈ theory M z) (hh : lt h d.classes ∈ theory M z)
    (hl : lt l d.rows ∈ theory M z) (hj : lt j d.columns ∈ theory M z)
    (hv : lt j N ∈ theory M z) (ha : le r j ∈ theory M z) :
    let T := u.pivotReference q b A B N m r F J μ i d y
    let Y := v.pivotReference q b A B N m r F J ν t d y'
    (adjust left (cell T (d.rows*h+l) j) ≐ cell Y (d.rows*h+l) j) ∈ theory M z := by
  intro T Y
  obtain ⟨classes,coords,rows,fill⟩ := dims
  let p := u.pivots q b A B N m r
  let w := v.pivots q b A B N m r
  have a := p.reference_entry q b r F J μ i h l j d y gen hx cover classes hm hi hh hl hj ha coords rows fill
  have c := w.reference_entry q b r F J ν t h l j d y' gen hx cover classes hm ht hh hl hj ha coords rows fill
  rw [classes] at hh
  rw [rows] at hl
  have eq := u.pivot_sum_eq v q b A B N m r d.columns h j hx hh hv hj ha
  ipra_derive [a,c,eq,hl,hj]
  cases left
  · exact a.eqTrans ((qmul_congr eq (.eqRefl _)).eqTrans c.eqSymm)
  · refine (point_congr a).eqTrans ((point_mul _ _).eqTrans (Prf.eqTrans ?_ c.eqSymm))
    exact qmul_congr ((p.classSum_real b d.columns h j).eqTrans eq)
      (p.fixed_coefficient q d.columns l j hl hj)

#print axioms auxiliary_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
