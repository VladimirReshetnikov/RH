import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPacketRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTranslatedSources
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTranslatedTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectHeight

/-! # Packet data indexed by the actual translate

Use a support column and a table of responses for each of the two
sides. The response at row h, column j and group element t is read
before any change of representative. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell table)
open PrincipalSlots (groupSize markedWeight markedParameter)
open TerminalCoefficientColumn (columnSources translatedSources shared_sources priced_support)
open TerminalGeneratorHankel (close)
open TerminalGeneratorReference (sources)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (info)
open TerminalLiftSamples (selectedTests)
open TerminalLiftSettled (Price)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalTraceGram renaming Data → TraceData

structure TranslatedTable where
  responses : PTm 1
  weights : PTm 1
  height : PTm 1

namespace TranslatedTable

variable {M : PRAModel} {z : M.V} {x r T H E : PTm 1} (a : TranslatedTable)

def packets (x : PTm 1) (d : TraceData 1) (r : PTm 1) :=
  sharedPackets x a.responses a.weights d.degree d.classes d.columns r

def checks (M : PRAModel) (z : M.V) (x : PTm 1) (d : TraceData 1) (r T H Y : PTm 1) :=
  columnSources d.generator d.degree T a.height a.weights d.support ∈ theory M z ∧
  le a.height H ∈ theory M z ∧ le (d.support*(two*a.height)) (pw two Y) ∈ theory M z ∧
  translatedSources M z d.generator a.responses d.degree T H d.classes d.coordinates
    d.columns (groupSize x) d.support r

theorem packet_sources (d : TraceData 1) (gen : Generated M z) (hx : dominatesAt M z x)
    (hr : le r d.columns ∈ theory M z)
    (hd : lt two T ∈ theory M z) (cost : le (groupSize x*T) E ∈ theory M z)
    (cap : le (groupSize x) H ∈ theory M z) (g : close d.generator d.degree E ∈ theory M z)
    {Y : PTm 1} (inputs : a.checks M z x d r T H Y) :
    sources d.generator (a.packets x d r) d.degree T H d.classes d.coordinates d.columns
      (groupSize x) d.support r ∈ theory M z :=
  shared_sources gen (hx.marked_sources hd cost cap g) inputs.1 inputs.2.1 hr inputs.2.2.2

def responseTests (M : PRAModel) (z : M.V) (x : PTm 1) (s : Family) (v : PTm 1) (p : Price)
    (d : TraceData 1) (r T : PTm 1) :=
  let u := monus d.columns r
  let J := scale p.H u
  let A := a.packets x d r
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
    ∀ t, lt t (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
      s.responseTest d.filling (cell A h j) (entry (cell a.responses h j) t)
        d.degree i j h d.rows d.coordinates d.support p.y (info d A T v) p.k p.x J (p.E*p.F)
        (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))
        t l ∈ theory M z

theorem selected (d : TraceData 1) (s : Family) (v : PTm 1) (p : Price)
    (hx : dominatesAt M z x) (hr : le r d.columns ∈ theory M z) (hp : le one p.H ∈ theory M z)
    (inputs : a.checks M z x d r T H p.Y) (test : a.responseTests M z x s v p d r T) :
    selectedTests M z s v p {d with group := groupSize x} (a.packets x d r) r T := by
  intro i hi
  let u := monus d.columns r
  let J := scale p.H u
  let V := info d (a.packets x d r) T v
  have bound := ipra_fact [w := inputs.1,hi,hp,h := inputs.2.2.1] =>
    priced_support (u := u) w hi hp h
  refine hx.shared_rows s a.responses a.weights d.filling d.rows d.coordinates d.support
    _ p.y V p.k p.x J (p.E*p.F) (top J (p.input u)) (bottom J (p.input u))
    (top J (p.output u)) (bottom J (p.output u)) hi hr bound ?_
  intro j hj h hh
  have hj' := ipra_fact [hj,hr] => le_trans hj hr
  exact s.packet_tests markedWeight d.filling a.responses (table (var 2) d.classes d.columns a.weights)
    d.degree i d.rows d.coordinates (groupSize x) d.support (inst1 markedParameter x) r p.y V
    p.k p.x J (p.E*p.F) (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u))
    (bottom J (p.output u)) hh hj' (test i hi j hj h hh)

#print axioms packet_sources
#print axioms selected

end TranslatedTable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
