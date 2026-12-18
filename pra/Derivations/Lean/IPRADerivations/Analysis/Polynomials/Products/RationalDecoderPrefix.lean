import IPRADerivations.Analysis.Polynomials.Products.RationalAddressDecoder
import IPRADerivations.Foundations.SequenceSegments

/-! # Stored segments survive materialization of the decoder domain -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAddressMap

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (stores stored_at stored_lt subst_stores subst_length)
open LeanProofs.IPRA.Foundations.SequencePrefix (prefix_through_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L o S : PTm n}

theorem decoder_stores (h : Γ ⊢[PRAAx] stores L o S) :
    Γ ⊢[PRAAx] stores (decoderList L) o S := by
  refine .andI (le_congr (.eqRefl _) (decoder_length L).eqSymm
    (le_trans h.andE₁ (le_succ_self _))) ?_
  ipra_enter [hi] with [h] using [subst_stores,subst_decoderList,subst_entry,subst_length]
  exact (prefix_through_entry (le_of_lt (stored_lt h hi))).eqTrans (stored_at h hi)

#print axioms decoder_stores

end LeanProofs.IPRA.Analysis.RationalAddressMap
