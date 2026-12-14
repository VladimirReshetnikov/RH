import IPRADerivations.Core.AlgebraTactics

/-! Completing a partial block to a multiple of the block size. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Foundations.BlockComplement

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_complement (D d t r : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (split : Γ ⊢[PRAAx] d ≐ D*t+r) :
    Γ ⊢[PRAAx] le t d ⋏ (monus D one*d+r ≐ D*monus d t) := by
  have ht : Γ ⊢[PRAAx] le t d := by ipra_le! with [hD,split]
  refine .andI ht ?_
  ipra_alg with [hD,ht,split]

theorem block_complement_div_mod (D d : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (quo d D) d ⋏
      (monus D one*d+rem d D ≐ D*monus d (quo d D)) :=
  block_complement _ _ _ _ hD (div_mod_at (Common.pos_of_one_le hD)).andE₁

#print axioms block_complement
#print axioms block_complement_div_mod

end LeanProofs.IPRA.Foundations.BlockComplement
