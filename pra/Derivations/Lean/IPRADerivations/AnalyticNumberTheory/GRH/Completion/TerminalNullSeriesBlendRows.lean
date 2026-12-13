import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMembers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendValue

/-! Separate selected-occurrence replay from the integrality of
the rescaled scalars. Only live records of the input rows are read. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def sampleReplays (D I : PTm 1) (Ω : Set (Fm PTm 1)) (P : PTm 1)
    (V T : PTm 2) (r t : PTm 1) : Prop :=
  ∀ i j : PTm 1, lt i r ∈ Ω → lt j (inst2 T i t) ∈ Ω →
    a.replaySlots D I Ω P (entry (inst2 V i t) j)

theorem flat_slots (D I P : PTm 1) (W V T : PTm 2) (r H t u : PTm 1)
    (data : a.sampleReplays D I (theory M x) P V T r t)
    (hu : lt u (r*H) ∈ theory M x) :
    a.replaySlots D I (theory M x) P (entry (flatRecords W V T r H t) u) := by
  have ctx := prepend hu (by simp [Uses] : Uses (theory M x) [])
  have b := close (maximal M x) ctx (sample_address r H u (item ctx 0))
  have h := close (maximal M x) ctx (flat_at W V T r H t u (item ctx 0))
  exact a.sample_slots D I P _ _ _ _ _ h (data _ _ b.1)

theorem flat_rows (D I P : PTm 1) (W V T : PTm 2) (r H t : PTm 1)
    (hp : prime a.p ∈ theory M x) (data : a.sampleReplays D I (theory M x) P V T r t)
    (weights : ∀ i j : PTm 1, lt i r ∈ theory M x → lt j (inst2 T i t) ∈ theory M x →
      integral a.p (sampleScalar (inst2 W i t) (inst2 V i t) j) ∈ theory M x) :
    a.powerRows D I (theory M x) P (flatRecords W V T r H t) (r*H) := by
  intro u hu
  have ctx := prepend hu (by simp [Uses] : Uses (theory M x) [])
  have b := close (maximal M x) ctx (sample_address r H u (item ctx 0))
  have h := close (maximal M x) ctx (flat_at W V T r H t u (item ctx 0))
  exact ⟨sample_integral _ _ _ _ _ _ hp h (weights _ _ b.1),a.flat_slots D I P W V T r H t u data hu⟩

#print axioms flat_slots
#print axioms flat_rows

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
