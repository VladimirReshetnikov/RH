import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectionSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySideLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneLift

/-! # Both sides of a lift sample from actual translated tables

The two observation programs may differ. Both use the same class
lists and generator, with one stronger pure trace estimate and a
single energy allowance for all the auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 101000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame rankCount)
open PrincipalSlots (groupSize)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorSchedule (traces scaled_precision)
open TerminalLiftPayload (Family)
open TerminalLiftSamples (Programs shortPair)
open TerminalLiftSettled (Price)
open TerminalLocalHeight (Budget)
open TerminalRateObservations (Heights precision)
open TerminalTraceGram renaming Data → TraceData
open TerminalTraceOne (observations)

variable {M : PRAModel} {z : M.V} {b x r E : PTm 1}

def pairData (a a' : TranslatedTable) (x : PTm 1) (d : TraceData 1) (r : PTm 1) : TraceData 1 :=
  {d with group := groupSize x, conjugate := a.packets x d r, original := a'.packets x d r}

def programs (s s' : Family) (f : Frame) (x b : PTm 1) : Programs :=
  ⟨framed s f x b, framed s' f x b, var 0, var 0⟩

theorem sample (a a' : TranslatedTable) (gen : Generated M z) (hx : dominatesAt M z x)
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (s s' : Family) (f : Frame) (price : Price)
    (d : TraceData 1) (h : Heights) (w : Budget) (extra Q : PTm 1)
    (hm : le one d.degree ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hs : le one d.support ∈ theory M z)
    (hr : le r d.columns ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates h.filling ∈ theory M z)
    (cap : le (groupSize x) h.entries ∈ theory M z)
    (tr : traces d.generator d.degree h.generator h.gap E ∈ theory M z) :
    let p := atCutoff price x
    let rows := {d with classes := rowCount b x}
    let q := pairData a a' x rows r
    let u := programs s s' f x b
    let T := precision q r h w p.H extra
    le one p.H ∈ theory M z →
    le (groupSize x*T) E ∈ theory M z →
    zle (ZT.ofNat (p.H*binaryLength Q)) w.short ∈ theory M z →
    shortPair M z q h r Q →
    a.checks M z x rows r T h.entries p.Y →
    a'.checks M z x rows r T h.entries p.Y →
    a.responseTests M z x u.conjugate u.left p rows r T →
    a'.responseTests M z x u.original u.right p rows r T →
    observations u p q r h w extra ∈ theory M z := by
  intro p rows q u T hp cost budget short left right tests tests'
  have card := hx.projection_size_of_occupied gen occupied
  have hc := (hx.row_count_of_occupied gen occupied).1
  have hg := hx.group_size_pos
  have hd : lt two T ∈ theory M z := by
    ipra_derive [tr]
    have gap := tr.andE₂.andE₂.andE₁
    have twice := le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two gap)
    exact le_trans (Common.succ_le_succ twice) (le_trans (le_add_right _ _)
      (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))))
  have both := ipra_fact [hd,hg,cost,tr] => scaled_precision hd hg cost tr
  obtain ⟨base,g⟩ := mem_and_iff.mp both
  have conj := a.side_test gen hx occupied s f price rows h w Q hb hr hf hd cost cap g
    hp budget short.1 left tests
  have orig := a'.side_test gen hx occupied s' f price rows h w Q hb hr hf hd cost cap g
    hp budget short.2 right tests'
  unfold observations
  ipra_derive [hm,hb,hc,hs,hr,base,hf,card,conj,orig]
  ipra_split! <;> assumption

#print axioms sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
