import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotFrame

/-! Replace the prescribed input coordinate of the local valuation criterion by a nonzero target entry in a row of rational codes. The evaluation uses the signed numerators of the entire row. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (width)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetExponential (scales)

variable {M : PRAModel} {x : M.V} (a : FrameData 1)
  (hp : prime a.p ∈ theory M x) (h : a.family.valid ∈ theory M x)
  (R i : PTm 1) (hi : lt i a.family.size ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include hp h hi hq in
theorem detecting_coordinate (u : PTm 1) :
    let H := rowOrder a.p u R i
    ∃ l : PTm 1, lt l (width (liftPacket a.p a.degree a.S H)) ∈ theory M x ∧
      (entry (a.changed u R i) l ≐ zero) ∉ theory M x := by
  intro H
  have use := ipra_uses [hp, h, hi, hq]
  have key := of_derivation use
    (a.sample_live u R i (item use 0) (item use 1) (item use 2) (item use 3))
  have pos := of_derivation use (a.positive (item use 0))
  exact surviving_coordinate a.p a.degree a.S H a.m a.J a.directions a.marks a.counts
    a.forward a.inverse a.edges a.N a.r a.Q (a.sample u R i) (a.family.detection a.p a.J u R i)
    hp pos key.1 key.2

def shift (D I d w : PTm 1) := shiftPrice a.p a.J D I d w a.cost

include hp hq in
theorem estimate_of_expansion (D I C d w : PTm 1)
    (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (limited : a.limited ∈ theory M x)
    {cost z : PTm 1} (live : (z ≐ zero) ∉ theory M x)
    (jet : jetExpansion (theory M x) a.p (rowOrder a.p (a.shift D I d w) R i)
      d cost (denominatorOf (entry R i)) z) :
    clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x := by
  have order := order_of_expansion a.p (zabs (numeratorOf (entry R i))) (a.shift D I d w)
    d cost _ z hp hq live jet
  have use := ipra_uses [hp, hs, perm, limited, order]
  exact of_derivation use (recover_price a.p a.J D I C d cost w a.cost a.fees (entry R i)
    (item use 0) (item use 1) (a.price (item use 0) (item use 2) (item use 3)) (item use 4))

include hp h hi hq in
theorem estimate (D I C d w : PTm 1)
    (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (limited : a.limited ∈ theory M x) :
    let u := a.shift D I d w
    let H := rowOrder a.p u R i
    let V := a.changed u R i
    ∃ l : PTm 1, lt l (width (liftPacket a.p a.degree a.S H)) ∈ theory M x ∧
      (entry V l ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, jetExpansion (theory M x) a.p H d cost (denominatorOf (entry R i)) (entry V l) →
        clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x) := by
  intro u H V
  obtain ⟨l,hl,nz⟩ := a.detecting_coordinate hp h R i hi hq u
  exact ⟨l,hl,nz,fun _ => a.estimate_of_expansion hp R i hq D I C d w hs perm limited nz⟩

#print axioms detecting_coordinate
#print axioms estimate_of_expansion
#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData
