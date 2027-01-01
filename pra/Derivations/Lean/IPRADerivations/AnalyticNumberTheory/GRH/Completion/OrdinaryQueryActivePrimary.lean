import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryActiveFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitRank

/-! # The primary readings suffice for full reference rank

The orbit has positive selected rank. Its first selected primary
column is nonzero, so its reading witnesses a nonzero projected
class. This also supplies the remaining supplementary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 110000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianTranslatedNonconstant (recode)
open SpreadColumnBasis (nonzero_first_primary)

theorem rank_from_primary {M : PRAModel} {z : M.V} (u : ColumnChoices) (p : PoolPlan)
    (b X m F J μ i : PTm 1) (y : PoolSide) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (hi : lt i (succ p.degreeIndex) ∈ theory M z) :
    let q := rankRequest
    let d := p.rows q b
    let R := d.rows*d.classes
    let r := p.rank q b
    let T := u.pivotReference q b X (candidates q b d.rows) R m r F J μ i d y
    (rank X R m ≐ r) ∈ theory M z →
    primaryReadings q b X m r T d M z →
    (rank T R d.columns ≐ d.columns) ∈ theory M z := by
  intro q d R r T hr first
  let B := candidates q b d.rows
  have guard := hx.rank_supply
  have ranks := (framed_lift_ranks q p.grid p.powerIndex p.degreeIndex zero
    (p.profile q b) (le_add_left _ _)).andE₁.andE₂.andE₂
  have pos : le one r ∈ theory M z := of_derivation (ipra_uses [guard]) ranks.andE₁
  have fit : le r d.columns ∈ theory M z := of_derivation (ipra_uses [guard]) ranks.andE₂.andE₁
  obtain ⟨h,l,hh,hl,nz⟩ := nonzero_first_primary B (candidateCount q b) gen hr pos
  have hj : lt zero d.columns ∈ theory M z := ipra_fact [pos,fit] => le_trans pos fit
  have live : neg (recode (cell T (d.rows*h+l) zero) ≐ qzero) ∈ theory M z := by
    ipra_derive [nz,e := first h l zero hh hl hj pos]
    exact .impI (nz.wk.impE (e.wk.eqSymm.eqTrans .hyp0))
  obtain ⟨a,ha,active⟩ := u.active_of_pivot q b X B R m r F J μ i d y
    gen hx cover rfl hi hh hl fit (j := zero) pos live
  exact u.rank_on_orbit p b X m F J μ i y gen hx cover hi hh ha active hr first

#print axioms rank_from_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
