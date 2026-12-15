import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRadix

/-! Decode one complete occurrence table from a polynomial term index and a lift coordinate index. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.PowerBlocks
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

def enumerated (p Q b F W A J L t w : PTm n) :=
  termChoices p b W A J (addressDigits p J L (Q*b*W) t) (addressDigits p J L F w) L
ipra_subst enumerated [subst_termChoices,subst_addressDigits]

theorem enumerated_valid (p Q b F W A J L t w r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] labelRange A L r)
    (ht : Γ ⊢[PRAAx] lt t (pw (Q*b*W) (repeatedCount p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw F (repeatedCount p J L))) :
    Γ ⊢[PRAAx] validPicks p Q r b F J (enumerated p Q b F W A J L t w) L := by
  unfold validPicks
  ipra_enter [hi] with [hp,ha,ht,hw] using [subst_prime,subst_labelRange,subst_repeatedCount,
    subst_enumerated,pw]
  ipra_scope i sh Δ shifting [p,Q,b,F,W,A,J,L,t,w,r]
  have hv := block_last_lt p' (entry J' i) (le_trans Common.one_le_two hp.andE₁)
  exact choices_valid_at p' Q' r' b' F' W' A' J' _ _ L' i _ ha hi hv
    (address_digits_bound _ _ _ _ _ _ _ ht hi hv)
    (address_digits_bound _ _ _ _ _ _ _ hw hi hv)

theorem enumerated_record (p Q b F W A J L t w r R c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] labelRange A L r)
    (ht : Γ ⊢[PRAAx] lt t (pw (Q*b*W) (repeatedCount p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw F (repeatedCount p J L))) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] recordValid p Q r b F (wordRecord J (enumerated p Q b F W A J L t w) L R c) := by
  unfold recordValid
  ipra_rw [recJ_wordRecord,recT_wordRecord,recLen_wordRecord,recWeight_wordRecord]
    using [subst_validPicks,subst_integral]
  exact .andI (enumerated_valid p Q b F W A J L t w r hp ha ht hw) hc

#print axioms enumerated_valid
#print axioms enumerated_record

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
