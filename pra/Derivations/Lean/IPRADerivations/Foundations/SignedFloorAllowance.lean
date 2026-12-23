import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Foundations.SignedFloor

/-! # An allowance for multiplying a signed floor

Reserve one unit for each copy of the quotient. The additive term
and the numerator can have either sign. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra
open LeanProofs.IPRA.AlgebraTactics (zt_mul_le_cancel_nat_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_weighted_floor (D c : PTm n) (a N b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D*(a+ZT.ofNat c))
      (ZT.ofNat c*N+ZT.ofNat D*b)) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat c*zfloor N D+b) := by
  apply zt_mul_le_cancel_nat_left hD
  ipra_zle zsl fit + 𝔞 c*zsl (zfloor_bounds N D hD).andE₂ + 𝔞 c

#print axioms le_weighted_floor

end LeanProofs.IPRA.Foundations.SignedFloor
