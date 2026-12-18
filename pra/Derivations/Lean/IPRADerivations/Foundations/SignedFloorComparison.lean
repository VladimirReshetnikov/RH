import IPRADerivations.Foundations.SignedFloor

/-! Remove the floor and a signed shift in one exact comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_shifted_floor_iff {D : PTm n} {a c : ZT n} (b t : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] ZT.eq a c) :
    (Γ ⊢[PRAAx] zle t (zfloor a D - b)) ↔
      (Γ ⊢[PRAAx] zle (ZT.ofNat D * (t + b)) c) := by
  constructor
  · intro ht
    have lo := (zfloor_bounds a D hD).andE₁
    ipra_zle zsl lo + 𝔞 D * zsl ht with -(ZT.toZ_eq h)
  · intro ht
    have hi := le_zfloor (t + b) a D hD (by ipra_zle zsl ht with ZT.toZ_eq h)
    ipra_zle zsl hi

#print axioms le_shifted_floor_iff

end LeanProofs.IPRA.Foundations.SignedFloor
