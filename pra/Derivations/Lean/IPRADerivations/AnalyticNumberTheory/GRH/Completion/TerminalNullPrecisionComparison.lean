import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionSurvival

/-! The replayed terms may use higher precision than the signed
comparison. Restrict to the real part and recover a natural witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf rowDenominator)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalModelNumerals (Generated)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def precisionComparison (D I : PTm 1) (Ω : Set (Fm PTm 1)) (N S V r H K c W : PTm 1)
    (t : ZT 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q N
  ∃ G : PTm 2,
    (∀ j : PTm 1, lt j (slotTerms N S V r) ∈ Ω →
      (coefficient (slotFilling N S V r) r d j ≐ qzero) ∉ Ω →
      (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ Ω →
      a.replayedCoefficient D I Ω K (inst2 G j (var 0))) ∧
    matchesSignedJet a.p H c W (fstT (gaussianSlotJet a.Q N S V r G)) t ∈ Ω

theorem precision_terms (D I N S V r H K c W : PTm 1) (t : ZT 1)
    (hp : prime a.p ∈ theory M x) (layout : slotLayout a.Q N S V r ∈ theory M x)
    (live : dvd (pw a.p (succ H)) (c * zabs t) ∉ theory M x)
    (cmp : a.precisionComparison D I (theory M x) N S V r H K c W t) :
    ∃ (G : PTm 2) (z : PTm 1),
      (∀ j : PTm 1, lt j (slotTerms N S V r) ∈ theory M x →
        a.replayedCoefficient D I (theory M x) K (inst2 G j (var 0))) ∧
      (rem z (pw a.p (succ H)) ≐ zero) ∉ theory M x ∧
      matchesJet a.p H W z (slotJet a.Q N S V r G) ∈ theory M x := by
  obtain ⟨G,terms,eq⟩ := cmp
  let q := pw a.p (succ H)
  let z := rem (signedWeight q c t) q
  have nz : neg (dvd q (c*zabs t)) ∈ theory M x := live
  have use := prepend hp (prepend nz (prepend eq (by simp [Uses] : Uses (theory M x) [])))
  refine ⟨slotSeries N S V r G,z,?_,?_,?_⟩
  · intro j hj
    rw [slot_series_at]
    exact a.replayed_supported D I K _ _ (fun active =>
      terms j hj active (a.supported_slot_degree N S V r j layout active))
  · have pos := pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) (succ H)
    exact close (maximal M x) use (precision_signed_live q c z t pos
      (signed_difference q c z t pos (.eqRefl _)) (item use 1))
  · exact close (maximal M x) use (matches_of_signed a.p H c W z _ t (item use 0) (.eqRefl _)
      (slot_match_signed a.p H c W a.Q N S V r G t (item use 2)))

#print axioms precision_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
