import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjacentEntries

/-! # One side of the lift estimate on the ordinary class lists

Nonempty lists suffice for the tuple bounds in the jet program.
The endpoint responses can still depend on the original translate. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 89000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame rankCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrincipalSlots (groupSize)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorHankel (close)
open TerminalLiftPayload (Family)
open TerminalLiftSamples (shortTest withLists side side_of_selected)
open TerminalLiftSettled (Price)
open TerminalLocalHeight (Budget)
open TerminalRateObservations (Heights prior)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalRestrictedMassPrice (mass)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} {b x r T E : PTm 1}

def framed (s : Family) (f : Frame) (x b : PTm 1) :=
  withLists s (rankComparison codeRows codeIndex) f cutoffCoordinate x b

def atCutoff (p : Price) (x : PTm 1) : Price :=
  let X := inst1 cutoffCoordinate x
  {p with x := X, k := nearRank X}

theorem side_test (a : TranslatedTable) (gen : Generated M z) (hx : dominatesAt M z x)
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (s : Family) (f : Frame) (price : Price)
    (d : TraceData 1) (h : Heights) (w : Budget) (Q : PTm 1)
    (hb : le one d.rows ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates h.filling ∈ theory M z)
    (hd : lt two T ∈ theory M z) (cost : le (groupSize x*T) E ∈ theory M z)
    (cap : le (groupSize x) h.entries ∈ theory M z) (g : close d.generator d.degree E ∈ theory M z) :
    let p := atCutoff price x
    let d' := {d with group := groupSize x}
    let G := framed s f x b
    le one p.H ∈ theory M z →
    zle (ZT.ofNat (p.H*binaryLength Q)) w.short ∈ theory M z →
    shortTest M z d' h (a.packets x d r) r Q →
    a.checks M z x d r T h.entries p.Y →
    a.responseTests M z x G (var 0) p d r T →
    side G (var 0) p d' (a.packets x d r) r T h.entries
      (prior h w p.H (monus d.columns r)).short ∈ theory M z := by
  intro p d' G hp budget short inputs test
  let A := a.packets x d r
  let L := (prior h w p.H (monus d.columns r)).short
  let u := monus d.columns r
  let J := scale p.H u
  have small := (hx.rank_family.frame_tuples_of_occupied occupied hx.cutoff_40 f).1
  apply (G.reads_iff_tests d' A r T h.entries (mass p.H u p.Y) L p.y (var 0) p.k p.x J (p.E*p.F)
    (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))
    (R := classRadix f b x) gen rfl small).mpr
  exact side_of_selected p d' h w Q hp hb hf budget short
    (a.packet_sources d gen hx hr hd cost cap g inputs)
    (a.selected d G (var 0) p hx hr hp inputs test)

#print axioms side_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
