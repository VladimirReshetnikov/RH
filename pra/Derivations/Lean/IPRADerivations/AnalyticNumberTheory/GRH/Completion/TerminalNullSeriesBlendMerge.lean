import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendIntegral

/-! Clear interpolation denominators after collecting equal power
records. The individual weights, and even the individual scalar fields,
may have denominators divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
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

theorem collected_powered (g : Generated M x) (D I P A T z : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (read : (z ≐ powerSum a.p (pw a.p a.J) D A T) ∈ theory M x)
    (slots : ∀ i : PTm 1, lt i T ∈ theory M x → a.replaySlots D I (theory M x) P (entry A i))
    (check : mergedIntegral (theory M x) a.p A T) :
    a.poweredCoefficient D I (theory M x) P z := by
  refine ⟨collectedTable A T,keyCount A T,?_,?_⟩
  · intro k hk
    exact ⟨collected_integral g a.p A T k hp hk check,a.collected_replay g D I P A T k hk slots⟩
  have ctx := prepend read (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (collected_sum _ _ _ _ _))

theorem merged_powered (g : Generated M x) (D I P : PTm 1) (W Y V T : PTm 2) (r : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst2 Y i (var 0) ≐ powerSum a.p (pw a.p a.J) D (inst2 V i (var 0)) (inst2 T i (var 0))) ∈ theory M x)
    (slots : a.sampleReplays D I (theory M x) P V T r (var 0))
    (check : mergedIntegral (theory M x) a.p
      (flatRecords W V T r (blendWidth T r) (var 0)) (r * blendWidth T r)) :
    a.poweredCoefficient D I (theory M x) P (RationalFiniteSum.sum (blendBody W Y) r (var 0)) := by
  refine a.collected_powered g D I P _ _ _ hp ?_ ?_ check
  · exact flat_sum g W Y V T _ _ _ r (blendWidth T r) (var 0) fun i hi =>
      ⟨width_bound T r i hi,data i hi⟩
  · exact fun u hu => a.flat_slots _ _ _ _ _ _ _ _ _ u slots hu

#print axioms collected_powered
#print axioms merged_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
