import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePure

/-! The common mesh controls the marked column and both polynomial pools.
The source bounds use only their heights, independently of the price
of the support column in the later norm estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrincipalSlots (groupSize)
open TerminalCoefficientColumn (shared_sources)
open TerminalGeneratorHankel (close)
open TerminalGeneratorReference (sources)
open TerminalLatticeSample (column_of_ready translated_of_ready pool_ready generator limit)
open TerminalLatticeSource (integers observed traceCost)
open TerminalTraceGram renaming Data → TraceData

theorem pool_sources {M : PRAModel} {z : M.V} (y : PoolSide) (d : TraceData 1)
    (F r T μ H : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (ht : lt two T ∈ theory M z)
    (fine : le (traceCost F d.degree (groupSize (var 0)*T)) μ ∈ theory M z)
    (stages : le (y.stages F d.degree T) μ ∈ theory M z)
    (hg : le (groupSize (var 0)) H ∈ theory M z) (hy : le (y.height F d.degree) H ∈ theory M z) :
    sources (observed F d.degree μ) ((y.table d r F μ).packets (var 0) d r) d.degree T H
      d.classes d.coordinates d.columns (groupSize (var 0)) d.support r ∈ theory M z := by
  let G := groupSize (var 0 : PTm 1)
  have pos := ipra_fact [ht] => le_trans Common.one_le_two (le_of_lt ht)
  have g : close (observed F d.degree μ) d.degree (G*T) ∈ theory M z := by
    ipra_derive [hm,int,rank,pos,fine,h := hx.group_size_pos]
    have a := generator F d.degree (G*T) μ hm int rank (Common.one_le_mul _ _ h pos) fine
    exact a.andE₂.andE₂.andE₂.andE₂.andE₂
  have weights := ipra_fact [hm,int,rank,pos,stages] =>
    column_of_ready y.support d.support
      (pool_ready F d.degree y.weights T μ (limit F d.degree y.weights) hm int rank pos
        (le_trans (le_add_left _ _) stages) (le_refl _))
  have values := ipra_fact [hm,int,rank,pos,stages,hy] =>
    pool_ready F d.degree y.values T μ H hm int rank pos
      (le_trans (le_add_right _ _) stages) (le_trans (le_add_right _ _) hy)
  exact shared_sources gen (hx.marked_sources ht (of_derivation .nil (le_refl (G*T))) hg g)
    weights (ipra_fact [hy] => le_trans (le_add_left _ _) hy) hr
    (translated_of_ready y.responses d.classes d.coordinates d.columns G d.support r values)

#print axioms pool_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
