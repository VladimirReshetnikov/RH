import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialRegularSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSingle

/-! # Detecting the determinant with a regular right block

The lifted rank is positive. Thus a regular coefficient system
has a nonempty set of rows, and the dual estimate applies.
The comparison can use the resulting bound on the width. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalRowElimination (shape)
open TerminalLatticeSample (fits)
open TerminalLatticeSource (integers)
open TerminalReferenceGram (reference_shape)

variable {M : PRAModel} {z : M.V} (p : PoolPlan) (b : PTm 1)

theorem rank_positive (hx : dominatesAt M z (var 0)) :
    le one (p.rank rankRequest b) ∈ theory M z :=
  of_derivation (ipra_uses [hx.rank_supply])
    (framed_lift_ranks rankRequest p.grid p.powerIndex p.degreeIndex zero (p.profile rankRequest b)
      (le_add_left _ _)).andE₁.andE₂.andE₂.andE₁

theorem live_of_regular (E μ i : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (int : integers p.polynomial (succ p.degreeIndex) ∈ theory M z)
    (valid : TerminalEulerRank.test p.polynomial (succ p.degreeIndex) ∈ theory M z)
    (hs : le one p.support ∈ theory M z)
    (field : (p.input rankRequest b).field.fieldTest ∈ theory M z) :
    let q := rankRequest
    let d := p.rows q b
    let F := p.polynomial
    let r := p.rank q b
    p.right.regularBlock d F r ∈ theory M z →
    le (singleGrid p.left p.right d F r E) μ ∈ theory M z → lt i d.degree ∈ theory M z →
    (le d.columns (d.rows*d.classes) ∈ theory M z →
      fits true (p.left.reading d F r μ i) (p.right.reading d F r μ i)
        (d.rows*d.classes) d.columns E (singleResolution p.left p.right d F r E) ∈ theory M z) →
    p.live q b ∈ theory M z := by
  intro q d F r reg fine hi near
  have hm : le one d.degree ∈ theory M z := of_derivation .nil (Common.one_le_succ p.degreeIndex)
  have hr := p.rank_fits b hx
  have hk : le one d.columns ∈ theory M z :=
    ipra_fact [pos := p.rank_positive b hx,hr] => le_trans pos hr
  have hc : le one d.classes ∈ theory M z := by
    ipra_derive [hm,hk,reg]
    exact OrderTactics.one_le_of_mul_right (RationalPolynomialSystem.regular_rows hm hk reg)
  let Y := p.right.reading d F r μ i
  have rect : shape Y (d.rows*d.classes) d.columns ∈ theory M z := by
    unfold Y PoolSide.reading TerminalLatticeSample.tableAt
    exact of_derivation .nil (reference_shape _ _ _ _ _ _ _ _ _ _ _)
  obtain ⟨full,A,B,R,S,j,hR,hS,hj,aligned⟩ := single_frame p.left p.right d F r E μ i gen hx
    hm int valid (of_derivation .nil (p.rows_positive q b)) hc hs hr hi reg fine near
  ipra_derive [int,valid,field,rect,full,hR,hS,hj,aligned]
  exact p.live_of_frame q b Y A B R S j int valid field rect full hR hS hj aligned

#print axioms rank_positive
#print axioms live_of_regular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
