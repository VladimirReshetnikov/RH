import IPRADerivations.Algebra.FiniteSeries.WordSupport

/-! # Only the constant term occupies the first degree block

A word of total degree zero has every exponent zero. Its Kronecker
address is therefore zero, regardless of the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree substitutedExponent)
open private degreeBody degree_body_at exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_zero_degree (d L e : PTm n) (w : Γ ⊢[PRAAx] word d L e zero) :
    Γ ⊢[PRAAx] e ≐ zero := by
  have degree := w.andE₂
  refine w.andE₁.eqSymm.eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hi] with [degree] using [subst_pairT,subst_decode,totalDegree]
  ipra_scope i sh Δ shifting [d,e,L]
  have bound := term_le_sum degreeBody (x := decode (succ d') e' L') hi
  rw [degree_body_at] at bound
  have digit := le_antisymm (le_congr (.eqRefl _) degree bound) (zero_le _)
  exact (exponent_body_at _ _ _).eqTrans ((congrMul digit (.eqRefl _)).eqTrans (zero_mul _))

theorem word_mask_head (d L i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordBlock d L))
    (w : Γ ⊢[PRAAx] inst2 wordMask i (pairT d L) ≐ zero) :
    Γ ⊢[PRAAx] i ≐ zero := by
  have qr := div_mod_unique_at (q := zero) (word_block_pos d L)
    (by ipra_ring : Γ ⊢[PRAAx] i ≐ wordBlock d L * zero + i) hi
  have h := word_of_mask _ _ _ w
  ipra_rw [qr.andE₁,qr.andE₂] at h using [subst_word]
  exact word_zero_degree _ _ _ h

#print axioms word_zero_degree
#print axioms word_mask_head

end LeanProofs.IPRA.Algebra.FiniteSeries
