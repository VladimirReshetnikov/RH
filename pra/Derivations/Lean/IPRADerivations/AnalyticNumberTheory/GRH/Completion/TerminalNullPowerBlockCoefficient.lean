import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockReplay

/-! A coefficient may be presented by the full power expansion.
The number of terms, all power indices and all grades are internal.
Only the selected occurrences have to come from the replay. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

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
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalDeterminantPrimeIntegral (integral)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def poweredCoefficient (D I : PTm 1) (Ω : Set (Fm PTm 1)) (H z : PTm 1) : Prop :=
  ∃ V T : PTm 1, a.powerRows D I Ω H V T ∧
    (z ≐ powerSum a.p (pw a.p a.J) D V T) ∈ Ω

theorem powered_replay (D I H z : PTm 1) (hp : prime a.p ∈ theory M x)
    (hD : le one D ∈ theory M x) (data : a.poweredCoefficient D I (theory M x) H z) :
    a.replayedCoefficient D I (theory M x) H z := by
  obtain ⟨V,T,rows,eq⟩ := data
  have use := prepend hp (prepend hD (prepend eq (by simp [Uses] : Uses (theory M x) [])))
  refine ⟨gradeTable a.p V T,selectedTable a.p (pw a.p a.J) D V T,T,
    a.selected_replay D I H V T hp rows,Or.inl ?_⟩
  have pos := pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) a.J
  exact close (maximal M x) use ((item use 2).eqTrans
    (power_sum_eq _ _ _ _ _ (item use 0) pos (item use 1)))

theorem powered_integral (g : Generated M x) (D I C H z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (data : a.poweredCoefficient D I (theory M x) H z) :
    integral a.p z ∈ theory M x :=
  a.replayed_integral g hp D I C hI hs perm lim H z (a.powered_replay D I H z hp hs.1 data)

#print axioms powered_replay
#print axioms powered_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
