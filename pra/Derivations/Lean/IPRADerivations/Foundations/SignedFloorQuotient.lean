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
  refine zle_of_comb (sl h + 𝔞 y) ?_ (by znn)
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,sl_def]
  simp only [ZT.toZ]
  ipra_simps
  ring

theorem zfloor_le_quotient (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (zfloor a D) (ZT.ofNat (quo a.pos D)) :=
  zfloor_le_quo a.pos a.neg hd

#print axioms zfloor_le_quotient

end LeanProofs.IPRA.Foundations.SignedFloor
