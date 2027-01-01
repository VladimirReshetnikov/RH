import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryActiveResponse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCandidateBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSelectedSupport

/-! # A nonzero selected entry detects a nonzero class coefficient

Keep the class and column fixed while removing the filling matrix.
The selected coordinate then uses the translated response table
installed by the pivot choices. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (prefixAddresses)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open TerminalGeneratorSide (nonzero_selected)
open TerminalLatticeSample (pool)
open TerminalTraceGram renaming Data → TraceData

theorem active_of_pivot {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)
    (b A B v m r F J μ i : PTm 1) (d : TraceData 1) (y : PoolSide) {h l j : PTm 1}
    (gen : Generated M z) (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : d.classes = rowCount b (var 0)) (hi : lt i d.degree ∈ theory M z)
    (hh : lt h d.classes ∈ theory M z) (hl : lt l d.rows ∈ theory M z)
    (hr : le r d.columns ∈ theory M z) (sel : lt j r ∈ theory M z) :
    let T := u.pivotReference q b A B v m r F J μ i d y
    neg (recode (cell T (d.rows*h+l) j) ≐ qzero) ∈ theory M z →
    ∃ a, lt a (liftCount b (var 0)) ∈ theory M z ∧
      neg (recode (projectionEntry b h a) ≐ qzero) ∈ theory M z := by
  intro T nz
  let p := u.pivots q b A B v m r
  let Y := (p.install q b r d y).withScalar q F J d.degree
  let P := (Y.table d r F μ).packets (var 0) d r
  let V := p.addressRows b r d.columns d.coordinates (length y.values)
  let U := prefixAddresses V r (liftCount b (var 0)) d.support d.coordinates
  have hj := ipra_fact [hr,sel] => le_trans sel hr
  obtain ⟨a,_,live⟩ := nonzero_selected (F := d.filling) (P := P) (m := d.degree) (i := i)
    (N := d.coordinates) (G := groupSize (var 0)) (X := d.support) hh hl hj sel nz
  exact active_of_response (p.translations d.columns) U (Y.table d r F μ).weights
    (pool F d.degree Y.values μ) d.coordinates d.support a gen hx cover classes hi hh hr sel
    (p.translation_lt hx hj) live

#print axioms active_of_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
