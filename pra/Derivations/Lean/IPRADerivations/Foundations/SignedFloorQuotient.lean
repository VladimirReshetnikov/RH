import IPRADerivations.Foundations.SignedFloor

/-! Natural upper bounds on a signed floor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm n}

theorem zfloor_le_quo (x y : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (zfloor ⟨x,y⟩ D) (ZT.ofNat (quo x D)) := by
  apply zfloor_le_of_lt_succ _ _ _ hd
  have h : Γ ⊢[PRAAx] le (succ x) (D * succ (quo x D)) :=
    Division.lt_mul_succ_quo (Common.pos_of_one_le hd)
  ipra_zle [show ZT.toZ Γ ⟨x,y⟩ = 𝔞 x - 𝔞 y from rfl] sl h + 𝔞 y

theorem zfloor_le_quotient (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (zfloor a D) (ZT.ofNat (quo a.pos D)) :=
  zfloor_le_quo a.pos a.neg hd

/-- Divide a signed upper bound by a positive natural denominator, rounding down. -/
theorem zle_quo_of_mul_le {a : ZT n} {b : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D * a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat (quo b D)) := by
  have up : Γ ⊢[PRAAx] zle (zfloor (ZT.ofNat b) D) (ZT.ofNat (quo b D)) :=
    zfloor_le_quo b zero hd
  ipra_zle zsl (le_zfloor _ _ _ hd h) + zsl up

#print axioms zfloor_le_quotient
#print axioms zle_quo_of_mul_le

end LeanProofs.IPRA.Foundations.SignedFloor
