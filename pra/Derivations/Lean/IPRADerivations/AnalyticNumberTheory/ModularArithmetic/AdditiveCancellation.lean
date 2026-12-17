import IPRADerivations.Foundations.ChineseRemainder

/-! # Cancellation and reflection of residue classes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m x y z N : PTm n}

/-- Translation by any natural number is injective on reduced residues. -/
theorem rem_add_cancel_right (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hx : Γ ⊢[PRAAx] lt x m) (hy : Γ ⊢[PRAAx] lt y m)
    (h : Γ ⊢[PRAAx] rem (x+z) m ≐ rem (y+z) m) : Γ ⊢[PRAAx] x ≐ y := by
  have e := rem_of_balanced_add hm (.eqRefl (x+z)) (.eqRefl (y+z)) (.eqRefl _) h
  exact (Division.div_mod_of_lt hm hx).andE₂.eqSymm.eqTrans
    (e.eqTrans (Division.div_mod_of_lt hm hy).andE₂)

/-- Reflection in a common upper bound respects congruences modulo any positive m. -/
theorem rem_reflect_congr (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hx : Γ ⊢[PRAAx] le x N) (hy : Γ ⊢[PRAAx] le y N)
    (e : Γ ⊢[PRAAx] rem x m ≐ rem y m) :
    Γ ⊢[PRAAx] rem (monus N x) m ≐ rem (monus N y) m :=
  rem_of_balanced_add hm ((add_comm _ _).eqTrans (eq_add_of_le hx).eqSymm)
    ((add_comm _ _).eqTrans (eq_add_of_le hy).eqSymm) e (.eqRefl _)

#print axioms rem_add_cancel_right
#print axioms rem_reflect_congr

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
