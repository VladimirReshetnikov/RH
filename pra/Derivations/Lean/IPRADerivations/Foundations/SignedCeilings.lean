import IPRADerivations.Foundations.SignedFloor

/-! # Exact signed ceilings

A proposed ceiling is determined by two adjacent multiples of
the positive denominator. In particular there is no rounding
charge on an exactly divisible numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b : ZT n} {d : PTm n}

theorem zceil_unique (hd : Γ ⊢[PRAAx] le one d)
    (lo : Γ ⊢[PRAAx] zle a (ZT.ofNat d*b))
    (hi : Γ ⊢[PRAAx] zle (ZT.ofNat d*b+ZT.ofNat one) (a+ZT.ofNat d)) :
    Γ ⊢[PRAAx] ZT.eq (zceil a d) b := by
  have h := zfloor_unique (-b) (-a) d hd (by ipra_zle zsl lo) (by ipra_zle zsl hi)
  unfold zceil
  ipra_lc ZT.toZ_eq h

theorem zceil_exact (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat d*b)) :
    Γ ⊢[PRAAx] ZT.eq (zceil a d) b :=
  zceil_unique hd (by ipra_zle 0 with -ZT.toZ_eq h) (by ipra_zle sl hd with ZT.toZ_eq h)

#print axioms zceil_unique
#print axioms zceil_exact

end LeanProofs.IPRA.Foundations.SignedFloor
