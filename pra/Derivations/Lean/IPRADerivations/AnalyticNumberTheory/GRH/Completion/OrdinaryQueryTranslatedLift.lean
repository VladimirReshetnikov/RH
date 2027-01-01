import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingleJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCharged
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftObservedNorms

/-! # Translated samples with a charged source and unit multipliers

Both families of jet matrices use the computed class lists. The
common generator estimate also supplies the full Hankel rank. The
source charge occurs once in the rate for each selected column. -/

set_option autoImplicit false
set_option maxHeartbeats 9400000
set_option maxRecDepth 112000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame rankCount)
open PrimeRemainderCenterName renaming source → centerSource
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration renaming Inputs → SourceInputs
open PrincipalSlots (groupSize)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorSchedule (traces)
open TerminalLiftCredit (charged charged_paid)
open TerminalLiftPayload (Family)
open TerminalLiftSettled (Price)
open TerminalLiftSamples (directCost directEnergy)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (rates)
open TerminalRateClearing (exact_scale)
open TerminalRateObservations (Heights precision)
open TerminalTraceGenerator (regular)
open TerminalTraceGram renaming Data → TraceData
open TerminalTraceOne (allowances units selectedBudget observed_norms)

variable {M : PRAModel} {z : M.V} {b x r E : PTm 1}

theorem paid_lift (a a' : TranslatedTable) (gen : Generated M z) (hx : dominatesAt M z x)
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (s s' : Family) (f : Frame) (price : Price)
    (d : TraceData 1) (h : Heights) (base : Budget) (extra : PTm 1)
    (hp : le one price.H ∈ theory M z)
    (paid : (atCutoff price x).paid (monus d.columns r) ∈ theory M z)
    (hm : le one d.degree ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hs : le one d.support ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates h.filling ∈ theory M z)
    (cap : le (groupSize x) h.entries ∈ theory M z)
    (tr : traces d.generator d.degree h.generator h.gap E ∈ theory M z)
    (pos : allowances h base ∈ theory M z) :
    let p := atCutoff price x
    let w := selectedBudget p r base
    let rows := {d with classes := rowCount b x}
    let q := pairData a a' x rows r
    let T := precision q r h w p.H extra
    le (groupSize x*T) E ∈ theory M z →
    zle (ZT.ofNat (directCost q h p.H)) w.short ∈ theory M z →
    a.checks M z x rows r T h.entries p.Y →
    a'.checks M z x rows r T h.entries p.Y →
    a.operatorTests M z x b s f price rows r T →
    a'.operatorTests M z x b s' f price rows r T →
    (regular d.generator d.degree ⋏ ((units q).field r).norms r
      (rates w p.H (monus d.columns r))) ∈ theory M z := by
  intro p w rows q T cost budget left right tj tj'
  let u := programs s.single s'.single f x b
  have tests := a.single_tests gen hx occupied s f price rows hp tj
  have tests' := a'.single_tests gen hx occupied s' f price rows hp tj'
  have obs := sample a a' gen hx occupied s.single s'.single f price d h w extra (directEnergy q h)
    hm hb hs hr hf cap tr hp cost budget
    ⟨.inl (of_derivation .nil (le_refl _)),.inl (of_derivation .nil (le_refl _))⟩ left right tests tests'
  ipra_derive [hp,pos,obs,paid]
  exact observed_norms u p q r h base extra hp paid pos obs

theorem charged_lift (a a' : TranslatedTable) (gen : Generated M z) (hx : dominatesAt M z x)
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (s s' : Family) (f : Frame) (S : SourceInputs) (t B I K L : PTm 1)
    (d : TraceData 1) (h : Heights) (base : Budget) (extra : PTm 1)
    (sources : (centerSource S.leftModulus S.twist ⋏ centerSource S.rightModulus S.twist) ∈ theory M z)
    (large : le (cutoffWithPlaces S t) (inst1 cutoffCoordinate x) ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (hm : le one d.degree ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hs : le one d.support ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates h.filling ∈ theory M z)
    (cap : le (groupSize x) h.entries ∈ theory M z)
    (tr : traces d.generator d.degree h.generator h.gap E ∈ theory M z)
    (pos : allowances h base ∈ theory M z) :
    let X := inst1 cutoffCoordinate x
    let p := charged S X t B I K L
    let w := selectedBudget p r base
    let rows := {d with classes := rowCount b x}
    let q := pairData a a' x rows r
    let T := precision q r h w p.H extra
    le (groupSize x*T) E ∈ theory M z →
    zle (ZT.ofNat (directCost q h p.H)) w.short ∈ theory M z →
    a.checks M z x rows r T h.entries p.Y →
    a'.checks M z x rows r T h.entries p.Y →
    a.operatorTests M z x b s f p rows r T →
    a'.operatorTests M z x b s' f p rows r T →
    (regular d.generator d.degree ⋏ ((units q).field r).norms r
      (rates w p.H (monus d.columns r))) ∈ theory M z := by
  intro X p w rows q T cost budget left right tj tj'
  have hp : le one p.H ∈ theory M z := ipra_fact [sources,large,hB] =>
    (exact_scale S X t B sources.andE₁ sources.andE₂ large hB).andE₁
  have paid := ipra_fact [sources,large,hB] =>
    charged_paid S X t B I K L (monus d.columns r) sources large hB
  exact paid_lift a a' gen hx occupied s s' f p d h base extra hp paid hm hb hs hr hf cap tr pos
    cost budget left right tj tj'

#print axioms paid_lift
#print axioms charged_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
