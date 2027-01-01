import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCandidateBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySameObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSelectedReading

/-! # The primary matrix is the initial part of the reference

Sample the signed dictionary at the selected rank. The resulting
matrix does not use the primary or supplementary pivots. Its entries
survive the pivot installation and the filling operation. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 90000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open TerminalGeneratorProjection (subst_target)
open TerminalGeneratorSide (reference selected_reading)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)

def primaryReference (b r F J μ i : PTm 1) (d : TraceData 1) (y : PoolSide) :=
  let T := u.primaryTable q b r F J μ d y
  let P := T.packets (var 0) {d with columns := r} r
  reference d.filling P d.degree i d.classes d.rows d.coordinates r (groupSize (var 0)) d.support r

theorem primary_reference_at (b A B v m r F J μ i : PTm 1) (d : TraceData 1) (y : PoolSide)
    {h l j : PTm 1} (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (classes : d.classes = rowCount b (var 0))
    (range : u.inRange b r d y M z) (hi : lt i d.degree ∈ theory M z)
    (hh : lt h d.classes ∈ theory M z) (hl : lt l d.rows ∈ theory M z)
    (hr : le r d.columns ∈ theory M z) (hv : lt j v ∈ theory M z) (sel : lt j r ∈ theory M z) :
    let T := u.pivotReference q b A B v m r F J μ i d y
    let X := u.primaryReference q b r F J μ i d y
    (cell T (d.rows*h+l) j ≐ cell X (d.rows*h+l) j) ∈ theory M z := by
  intro T X
  let p := u.pivots q b A B v m r
  let Y := (p.install q b r d y).withScalar q F J d.degree
  let D := Y.table d r F μ
  let E := u.primaryTable q b r F J μ d y
  let P := D.packets (var 0) d r
  let Q := E.packets (var 0) {d with columns := r} r
  have hj := ipra_fact [sel,hr] => le_trans sel hr
  refine selected_reading d.filling P Q d.degree i d.coordinates (groupSize (var 0)) d.support
    gen hh hl hj sel sel ?_
  intro a ha
  refine same_observation (R := D.responses) (R' := E.responses) (x := var 0) (X := d.support)
    (a := a) D.weights gen hh hr (of_derivation .nil (le_refl r)) sel hi ?_
  intro t ht w hw
  ipra_derive [e := u.primary_value q A B v m F J μ d y hx cover classes range hh hv hj sel ht hw ha]
  ipra_rw [e] using [subst_target]

#print axioms primary_reference_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
