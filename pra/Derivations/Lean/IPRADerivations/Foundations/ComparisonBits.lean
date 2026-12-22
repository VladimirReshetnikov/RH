import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.BoundedSyntax

/-! # Strict comparison by a Boolean program or a truncated difference

The bit for `a < b` is the sign of `b ∸ a`. In particular, equality
belongs to the zero branch. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lt_bit_spec (a b : PTm n) : Γ ⊢[PRAAx]
    (ltBit a b ≐ one ⋏ lt a b) ⋎ (ltBit a b ≐ zero ⋏ le b a) := by
  ipra_rcases lt_or_le a b as below | above
  · exact .orI₁ (.andI ((lt_bit_one_iff _ _).iffMpr below) below)
  · exact .orI₂ (.andI (lt_bit_zero_of_le above) above)

theorem sg_monus_eq_lt_bit (a b : PTm n) : Γ ⊢[PRAAx] sg (monus b a) ≐ ltBit a b := by
  ipra_rcases lt_bit_spec a b as ⟨bit, high⟩ | ⟨bit, low⟩
  · exact (Common.sg_of_one_le (Common.one_le_monus_of_lt a b high)).eqTrans bit.eqSymm
  · exact (Common.congrSg low).eqTrans (sg_zero.eqTrans bit.eqSymm)

#print axioms lt_bit_spec
#print axioms sg_monus_eq_lt_bit

end LeanProofs.IPRA.Foundations.BoundedSyntax
