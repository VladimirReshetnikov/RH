import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSources
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameReadings

/-! # Transfer of the labelled tables to the two fixed blocks

The marked column, response list and weight list have separate recovery
bounds. At the same mesh the two packet tables both satisfy the source
tests, so the labelled reading estimates survive exact recovery. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 72000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrincipalSlots (groupSize)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorGap (divisor)
open TerminalLatticeSample (aligned at_label entryCap entryLoss pairFits)
open TerminalLatticeSource (gap integers observed radius traceCost)
open TerminalTraceGram renaming Data → TraceData
open private change_block from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameReadings

variable {M : PRAModel} {z : M.V} (y y' : PoolSide) (d : TraceData 1) (F r : PTm 1)

theorem pool_aligned (T μ B K J i Y w R : PTm 1)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z)
    (hr : le r d.columns ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hs : le one d.support ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates K ∈ theory M z)
    (ht : lt two T ∈ theory M z)
    (fine : le (traceCost F d.degree (groupSize (var 0)*T)) μ ∈ theory M z)
    (l : le (y.stages F d.degree T) μ ∈ theory M z)
    (u : le (y'.stages F d.degree T) μ ∈ theory M z)
    (hg : le (groupSize (var 0)) B ∈ theory M z)
    (hl : le (y.height F d.degree) B ∈ theory M z)
    (hu : le (y'.height F d.degree) B ∈ theory M z)
    (point : TerminalGeneratorProjection.query (observed F d.degree μ) d.degree (radius F d.degree)
      (divisor (gap F d.degree)) T i w R ∈ theory M z)
    (pair : pairFits (sampleTrace y y' d F r μ) r i Y J R ∈ theory M z) :
    let a := {d with group := groupSize (var 0)}
    aligned (fixedField y y' d F r) Y
      (entryLoss a (radius F d.degree) (divisor (gap F d.degree)) B K J)
      (entryCap a B K J) R w ∈ theory M z := by
  intro a
  let t := sampleTrace y y' d F r μ
  have left := y.pool_sources d F r T μ B gen hx hm int rank hr ht fine l hg hl
  have right := y'.pool_sources d F r T μ B gen hx hm int rank hr ht fine u hg hu
  have lx := y.recover_family d hx hm int rank hr ht fine l
  have rx := y'.recover_family d hx hm int rank hr ht fine u
  ipra_derive [point,hb,hs,hr,hf,left,right,pair,lx,rx]
  have fit := at_label t r i Y w _ _ T R B K J point hb hs hr hf left right pair
  have el := t.block_of_packets t.conjugate r _ lx
  have er := t.block_of_packets t.original r _ rx
  exact .andI (change_block true _ _ _ _ _ _ _ _ el fit.andE₁)
    (change_block false _ _ _ _ _ _ _ _ er fit.andE₂)

#print axioms pool_aligned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
