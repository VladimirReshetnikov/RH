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

theorem sample_slots (D I P u w V T j : PTm 1)
    (h : (u ≐ samplePack w V T j) ∈ theory M x)
    (rows : lt j T ∈ theory M x → a.replaySlots D I (theory M x) P (entry V j)) :
    a.replaySlots D I (theory M x) P u := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have split : lt j T ∈ theory M x ∨ le T j ∈ theory M x := close (maximal M x) nil (lt_or_le j T)
  rcases split with live|late
  · have ctx := prepend h (prepend live nil)
    exact a.replay_reweight D I P u _ _ (close (maximal M x) ctx
      ((item ctx 0).eqTrans (sample_live w V T j (item ctx 1)))) (rows live)
  have ctx := prepend h (prepend late nil)
  exact a.replay_empty D I P u (close (maximal M x) ctx
    ((item ctx 0).eqTrans (sample_inactive w V T j (item ctx 1))))

theorem sample_integral (p u w V T j : PTm 1)
    (hp : prime p ∈ theory M x) (h : (u ≐ samplePack w V T j) ∈ theory M x)
    (liveWeight : lt j T ∈ theory M x → integral p (sampleScalar w V j) ∈ theory M x) :
    integral p (powerScalar u) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have split : lt j T ∈ theory M x ∨ le T j ∈ theory M x := close (maximal M x) nil (lt_or_le j T)
  rcases split with live|late
  · have ctx := prepend h (prepend live (prepend (liveWeight live) nil))
    have e := (item ctx 0).eqTrans (sample_live w V T j (item ctx 1))
    exact close (maximal M x) ctx (integral_congr p (reweight_scalar _ _ _ e) (item ctx 2))
  have ctx := prepend h (prepend late (prepend hp nil))
  have e := (item ctx 0).eqTrans (sample_inactive w V T j (item ctx 1))
  apply close (maximal M x) ctx
  ipra_rw [e] using [RationalDeterminantPrimeIntegral.subst_integral,subst_powerScalar]
  exact integral_congr p (pack_scalar _ _ _ _ _ _) (TerminalJetExponential.zero_integral _ (item ctx 2))

#print axioms sample_slots
#print axioms sample_integral

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
