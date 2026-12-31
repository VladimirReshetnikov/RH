import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFrameObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountShort

/-! # A single binary length for the auxiliary columns on either side

Use the original short allowance at the scaled denominator.
The same numerical comparison works across the generator labels
and for both packet tables. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalDirectBound (energy auxiliary)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorReference (sources)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (info)
open TerminalLiftSettled (Price)
open TerminalLocalHeight (Budget)
open TerminalRateAccount (cover)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalRateObservations (Heights prior)
open TerminalRestrictedMassPrice (mass)
open TerminalTraceGram (Data)

def directCost (d : Data 1) (h : Heights) (D : PTm 1) :=
  D * binaryLength (energy d.rows d.classes d.coordinates d.group h.entries h.filling)

def selectedTests (M : PRAModel) (z : M.V) (s : Family) (v : PTm 1) (p : Price)
    (d : Data 1) (A r T : PTm 1) :=
  let u := monus d.columns r
  let J := scale p.H u
  ∀ i, lt i d.degree ∈ theory M z →
    s.rowTests M z d.filling A d.degree i d.classes d.rows d.coordinates d.group d.support r
      (mass p.H u p.Y) p.y (info d A T v) p.k p.x J (p.E*p.F)
      (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))

theorem side_of_selected {M : PRAModel} {z : M.V} {s : Family} {v A r T : PTm 1}
    (p : Price) (d : Data 1) (h : Heights) (b : Budget)
    (hp : le one p.H ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates h.filling ∈ theory M z)
    (budget : zle (ZT.ofNat (directCost d h p.H)) b.short ∈ theory M z)
    (src : sources d.generator A d.degree T h.entries d.classes d.coordinates
      d.columns d.group d.support r ∈ theory M z)
    (tests : selectedTests M z s v p d A r T) :
    sideTests M z s v p d A r T h.entries (prior h b p.H (monus d.columns r)).short := by
  refine ⟨src,?_⟩
  intro i hi
  refine ⟨tests i hi,?_⟩
  ipra_derive [hp,hb,hf,budget,src,hi]
  exact auxiliary src hf hb hi (cover p.H (monus d.columns r) _ hp b.short budget)

#print axioms side_of_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples
