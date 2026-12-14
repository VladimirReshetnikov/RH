import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingEnumerate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScheduleDegree

/-! Read the edge and the resulting total degree directly from a decoded term index. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem choices_scheduled (p b W A J U R L : PTm n) :
    Γ ⊢[PRAAx] scheduled p A J (termChoices p b W A J U R L) L := by
  unfold scheduled
  ipra_enter [hi] using [subst_termChoices]
  unfold scheduledRow
  ipra_enter [hv] with [hi] using [subst_termChoices,subst_entry]
  exact choices_edge _ _ _ _ _ _ _ _ _ _ hi hv

theorem enumerated_degree (p Q b F W A J L t w E : PTm n) :
    Γ ⊢[PRAAx] wordDegree p J (enumerated p Q b F W A J L t w) L E ≐
      couplingTotal p (chosenExponents E A L) J L :=
  scheduled_degree _ _ _ _ _ _ (choices_scheduled _ _ _ _ _ _ _ _)

#print axioms choices_scheduled
#print axioms enumerated_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
