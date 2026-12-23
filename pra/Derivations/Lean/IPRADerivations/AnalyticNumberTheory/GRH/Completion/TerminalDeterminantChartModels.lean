import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartEstimate
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Valuation estimates for the chart at a generated point

Any construction of the local stacks on the combined row can be used
with this height test. All comparisons use the same rational norm. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGainCofinalSource (data)
open TerminalIndexCofinal (copiesAt)
open TerminalJoinNearBound (rankFraction)
open TerminalLocalHeight (Chart)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}

theorem chart_estimates_at_point (s : Inputs) (t B I Q r v : PTm 1) (a : Chart) (d T : PTm 1)
    (gen : Generated M x)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : (source s.leftModulus s.twist ⋏ source s.rightModulus s.twist) ∈ theory M x)
    (large : le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate ∈ theory M x)
    (div : dvd s.leftModulus (two*(s.twist+one)) ∈ theory M x)
    (hB : le one B ∈ theory M x)
    (bounds : (le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate)) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hr : le one r ∈ theory M x) (rv : le r v ∈ theory M x)
    (fit : rankFraction s cutoffCoordinate t r v ∈ theory M x)
    (hm : le one a.degree ∈ theory M x) (hp : le one a.power ∈ theory M x)
    (copiesFit : le T (copiesAt s t B v d) ∈ theory M x) (nz : nonzero Q ∈ theory M x)
    (test : chartHeightTest s t B I Q r v a ∈ theory M x) :
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    let h := a.clearing
    let A := valuationClearing z h
    let extra := succ (denominatorOf Q)
    let arch := principalChartCap s t B I Q r v a
    let Ω := theory M x
    a.index = TerminalIndexTable.table z a.power T →
    localStacks z Q h r (count z+extra) (combinedRow z h r a.combined) Ω →
    le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧ nonzero Q ∈ Ω ∧
    rankFraction s cutoffCoordinate t r v ∈ Ω ∧
    under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate t B)
      (ZT.ofNat h*arch) ∈ Ω ∧
    principalNet s t B I A h r (valuationRow z Q h r) extra v arch ∈ Ω := by
  intro z h A extra arch Ω index rows
  refine ⟨hB,?_,nz,fit,?_,?_⟩
  · ipra_derive [hm,hp,hr]
    have hh := Common.one_le_mul _ _ hm hp
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
      (factorial_positive z.far) (Common.one_le_mul _ _ hh
        (Common.one_le_mul _ _ (factorial_positive _) (factorial_positive _)))) hh) hr
  · ipra_derive [sources,large,hB,nz,test]
    exact under_of_chart_test s t B I Q r v a sources
      (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)) hB nz test
  · refine principal_net_of_unsplit s t B I Q h r v arch gen (combinedRow z h r a.combined) rows ?_
    ipra_derive [sources,large,div,hB,bounds,hd,rv,fit,hm,hp,copiesFit]
    exact upper_net_at_chart_cap s t B I Q r v a d T left right sources large div hB bounds hd rv
      fit hm hp copiesFit index

#print axioms chart_estimates_at_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
