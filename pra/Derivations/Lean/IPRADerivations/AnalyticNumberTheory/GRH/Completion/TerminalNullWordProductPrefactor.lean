import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripAllowance

/-! Split the target price between the complete powered word and an arbitrary prefactor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (gradesAt transposeInput tariffsAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingKronecker (substitutedExponent)
variable (a : FamilyNetwork n)

theorem price_at_target (H b I d J T m R j : PTm n)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges + totalDegree R (slotCount a.Q b)) d)
    (target : Γ ⊢[PRAAx] wordIndex a.p J T m + substitutedExponent R (succ d) (slotCount a.Q b) ≐ j)
    (live : Γ ⊢[PRAAx] neg (wordProduct a.p J (factorValues a H b d J T m) m ≐ zero)) :
    let N := slotCount a.Q b
    let C := gradesAt a b I
    let A := factorGrades a.p J T m d N C
    Γ ⊢[PRAAx] mass a.p J A m + TerminalJetChain.charge C R N ≐ coefficientCharge a b I d j := by
  intro N C A
  have part := live_word a H b d C J T m (le_trans (le_add_right _ _) room) live
  have extra := priced_of_counts d N C R _ _ _ (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (le_trans (le_add_left _ _) room)
  have all := priced_add _ _ _ _ _ _ _ _ _ part extra room
  ipra_rw [target] at all using [subst_pricedWord]
  exact all.andE₂.eqSymm

#print axioms price_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
