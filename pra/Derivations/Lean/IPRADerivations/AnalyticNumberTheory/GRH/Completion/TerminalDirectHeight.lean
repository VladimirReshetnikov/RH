import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianAuxiliaryColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFrameObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountShort

/-! # A single binary length for the auxiliary columns on either side

Use a common squared norm bound at every generator label. It may
come from the packet and filling heights or from the actual filled
columns. The heights still control the sampling precision. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianColumnEnergy (auxiliary_mono)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalArgmin (transitive)
open TerminalGeneratorSide (reference)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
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

def directEnergy (d : Data 1) (h : Heights) :=
  energy d.rows d.classes d.coordinates d.group h.entries h.filling

def directCost (d : Data 1) (h : Heights) (D : PTm 1) :=
  D * binaryLength (directEnergy d h)

def filled (d : Data 1) (A r i : PTm 1) :=
  reference d.filling A d.degree i d.classes d.rows d.coordinates d.columns d.group d.support r

def shortTest (M : PRAModel) (z : M.V) (d : Data 1) (h : Heights) (A r Q : PTm 1) :=
  le (directEnergy d h) Q ∈ theory M z ∨
    ∀ i, lt i d.degree ∈ theory M z →
      auxiliaryColumns one (filled d A r i) (d.rows*d.classes) d.columns r zero (natCode Q) ∈ theory M z

def shortPair (M : PRAModel) (z : M.V) (d : Data 1) (h : Heights) (r Q : PTm 1) :=
  shortTest M z d h d.conjugate r Q ∧ shortTest M z d h d.original r Q

def selectedTests (M : PRAModel) (z : M.V) (s : Family) (v : PTm 1) (p : Price)
    (d : Data 1) (A r T : PTm 1) :=
  let u := monus d.columns r
  let J := scale p.H u
  ∀ i, lt i d.degree ∈ theory M z →
    s.rowTests M z d.filling A d.degree i d.classes d.rows d.coordinates d.group d.support r
      (mass p.H u p.Y) p.y (info d A T v) p.k p.x J (p.E*p.F)
      (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))

theorem side_of_selected {M : PRAModel} {z : M.V} {s : Family} {v A r T : PTm 1}
    (p : Price) (d : Data 1) (h : Heights) (b : Budget) (Q : PTm 1)
    (hp : le one p.H ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates h.filling ∈ theory M z)
    (budget : zle (ZT.ofNat (p.H*binaryLength Q)) b.short ∈ theory M z)
    (short : shortTest M z d h A r Q)
    (src : sources d.generator A d.degree T h.entries d.classes d.coordinates
      d.columns d.group d.support r ∈ theory M z)
    (tests : selectedTests M z s v p d A r T) :
    sideTests M z s v p d A r T h.entries (prior h b p.H (monus d.columns r)).short := by
  refine ⟨src,?_⟩
  intro i hi
  refine ⟨tests i hi,?_⟩
  have paid := ipra_fact [hp,budget] => cover p.H (monus d.columns r) Q hp b.short budget
  rcases short with cap | cols
  · ipra_derive [hb,hf,src,hi,cap,paid]
    exact auxiliary src hf hb hi (transitive (natCode_order _ _ cap) paid)
  · ipra_derive [small := cols i hi,paid]
    exact auxiliary_mono small paid

#print axioms side_of_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples
