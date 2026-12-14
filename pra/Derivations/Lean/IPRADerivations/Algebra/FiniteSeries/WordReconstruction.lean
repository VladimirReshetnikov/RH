import IPRADerivations.Algebra.FiniteSeries.WordProjection
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Recovering the word and its degree from a raw table position -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Foundations.FiniteSetExponential (curry_ev entry_dB cB_at evT)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each raw address z below the block size re-encodes from its digits.
Their total may exceed the degree cutoff. -/
theorem word_of_block (d U z : PTm n) (hz : Γ ⊢[PRAAx] lt z (wordBlock d U)) :
    Γ ⊢[PRAAx] word d U z (wordDegree d U z) := by
  refine .andI ?_ (.eqRefl _)
  refine .eqTrans ?_ (curry_ev (Common.succ_pos d) hz)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_decode]
  ipra_scope i sh Δ shifting [d]
  refine (exponent_body_at _ _ _).eqTrans (Prf.eqTrans ?_ (cB_at evT _ _ _).eqSymm)
  exact congrMul ((decode_at _ _ _ _ hi).eqTrans (entry_dB (Common.succ_pos d') _ _).eqSymm) (.eqRefl _)

/-- Taking the remainder recovers the low word without any degree hypothesis. -/
theorem word_index_rem (d U z k : PTm n) (hz : Γ ⊢[PRAAx] lt z (wordBlock d U)) :
    Γ ⊢[PRAAx] rem (wordIndex d U z k) (wordBlock d U) ≐ z :=
  (div_mod_unique_at (q := k) (word_block_pos d U) (.eqRefl _) hz).andE₂

/-- A raw address that lands in the retained range always passes the mask. -/
theorem word_mask_of_block (d U z i : PTm n) (hz : Γ ⊢[PRAAx] lt z (wordBlock d U))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U))
    (hit : Γ ⊢[PRAAx] wordIndex d U z (wordDegree d U z) ≐ i) :
    Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero := by
  have room := word_index_room _ _ _ _ (lt_congr hit.eqSymm (.eqRefl _) hi)
  exact (congrInst2 _ hit.eqSymm (.eqRefl _)).eqTrans
    (word_mask_of_index _ _ _ _ (word_of_block _ _ _ hz) room)

#print axioms word_of_block
#print axioms word_index_rem
#print axioms word_mask_of_block

end LeanProofs.IPRA.Algebra.FiniteSeries
