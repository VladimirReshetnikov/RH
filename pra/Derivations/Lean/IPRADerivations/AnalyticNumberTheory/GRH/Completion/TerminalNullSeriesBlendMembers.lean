import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSlots

/-! Read the selected occurrences in each live sample. Empty
padding contributes neither obligations nor prime denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalMatrixAlgebra (integral_congr)
open Primes (prime)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- A sample or template record is either padding or a reweighted live record.
Only the second case requires replay and integrality of the chosen weight. -/
def selectedRecord (Ω : Set (Fm PTm 1)) (u v c : PTm 1) (live : Fm PTm 1) : Prop :=
  (u ≐ emptyPack) ∈ Ω ∨ live ∈ Ω ∧ (u ≐ reweight v c) ∈ Ω

theorem replay_selection (D I P : PTm 1) {u v c : PTm 1} {live : Fm PTm 1}
    (read : selectedRecord (theory M x) u v c live)
    (rows : live ∈ theory M x → a.replaySlots D I (theory M x) P v) :
    a.replaySlots D I (theory M x) P u := by
  rcases read with empty | ⟨ok,h⟩
  · exact a.replay_empty D I P u empty
  · exact a.replay_reweight D I P u v c h (rows ok)

theorem integral_of_selection {p u v c : PTm 1} {live : Fm PTm 1}
    (hp : prime p ∈ theory M x) (read : selectedRecord (theory M x) u v c live)
    (weight : live ∈ theory M x → integral p c ∈ theory M x) :
    integral p (powerScalar u) ∈ theory M x := by
  rcases read with empty | ⟨ok,h⟩
  · have use := ipra_uses [empty, hp]
    refine of_derivation use ?_
    have hu : _ ⊢[PRAAx] u ≐ emptyPack := item use 0
    ipra_rw [hu] using [subst_integral, subst_powerScalar]
    exact integral_congr (.eqRefl p) (pack_scalar _ _ _ _ _ _).eqSymm
      (TerminalJetExponential.zero_integral _ Prf.hyp1)
  exact of_derivation (ipra_uses [h, weight ok])
    (integral_congr (.eqRefl p) (reweight_scalar u v c Prf.hyp0).eqSymm Prf.hyp1)

private theorem sample_selection {u w V T j : PTm 1}
    (h : (u ≐ samplePack w V T j) ∈ theory M x) :
    selectedRecord (theory M x) u (entry V j) (sampleScalar w V j) (lt j T) := by
  have split : lt j T ∈ theory M x ∨ le T j ∈ theory M x := of_derivation .nil (lt_or_le j T)
  rcases split with live | late
  · exact .inr ⟨live, of_derivation (ipra_uses [h, live])
      (Prf.hyp0.eqTrans (sample_live w V T j Prf.hyp1))⟩
  · exact .inl (of_derivation (ipra_uses [h, late])
      (Prf.hyp0.eqTrans (sample_inactive w V T j Prf.hyp1)))

theorem sample_slots (D I P u w V T j : PTm 1)
    (h : (u ≐ samplePack w V T j) ∈ theory M x)
    (rows : lt j T ∈ theory M x → a.replaySlots D I (theory M x) P (entry V j)) :
    a.replaySlots D I (theory M x) P u := by
  exact a.replay_selection D I P (sample_selection h) rows

theorem sample_integral (p u w V T j : PTm 1)
    (hp : prime p ∈ theory M x) (h : (u ≐ samplePack w V T j) ∈ theory M x)
    (liveWeight : lt j T ∈ theory M x → integral p (sampleScalar w V j) ∈ theory M x) :
    integral p (powerScalar u) ∈ theory M x := by
  exact integral_of_selection hp (sample_selection h) liveWeight

#print axioms replay_selection
#print axioms integral_of_selection
#print axioms sample_slots
#print axioms sample_integral

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
