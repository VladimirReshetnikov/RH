import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowWitness

/-! Choose the coordinate and row before asking for the jet comparison. An expansion at either the full sum or its live weighted contribution suffices for the same local inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FrameData 1)
    (hp : prime a.p ∈ theory M x) (h : a.family.valid ∈ theory M x)
    (R i : PTm 1) (hi : lt i a.family.size ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
    (cap : a.coversLabels ∈ theory M x)

include hp h hi hq cap

theorem product_estimate (g : Generated M x) (D I C d w : PTm 1)
    (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (limited : a.limited ∈ theory M x) :
    let u := a.shift D I d w
    let H := rowOrder a.p u R i
    let q := entry R i
    ∃ l j : PTm 1, lt l a.degree ∈ theory M x ∧ lt j a.family.size ∈ theory M x ∧
      (entry (a.products u R i) l ≐ zero) ∉ theory M x ∧ (a.contribution u R i l j ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1,
        (jetExpansion (theory M x) a.p H d cost (denominatorOf q) (entry (a.products u R i) l) ∨
         jetExpansion (theory M x) a.p H d cost (denominatorOf q) (a.contribution u R i l j)) →
        clearedEstimate a.p a.J D I C d cost w a.fees q ∈ theory M x) := by
  intro u H q
  obtain ⟨l,j,hl,hj,nz,term⟩ := a.contribution_witness hp h R i hi hq cap g u
  refine ⟨l,j,hl,hj,nz,term,?_⟩
  intro cost jet
  have bound (z : PTm 1) (live : (z ≐ zero) ∉ theory M x)
      (exp : jetExpansion (theory M x) a.p H d cost (denominatorOf q) z) :
      clearedEstimate a.p a.J D I C d cost w a.fees q ∈ theory M x := by
    have order := order_of_expansion a.p (zabs (numeratorOf q)) u d cost _ z hp hq live exp
    have data := prepend perm (prepend limited (prepend order (by simp [Uses] : Uses (theory M x) [])))
    have use := prepend hp (prepend hs data)
    exact close (maximal M x) use (recover_price a.p a.J D I C d cost w a.cost a.fees q
      (item use 0) (item use 1) (a.price (item use 0) (item use 2) (item use 3)) (item use 4))
  exact jet.elim (bound _ nz) (bound _ term)

#print axioms product_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData
