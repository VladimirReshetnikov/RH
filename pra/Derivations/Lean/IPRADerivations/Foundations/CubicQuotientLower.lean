import IPRADerivations.Foundations.CubicQuotientBounds

/-! # Lower bounds for a rounded cubic quotient

A lower bound proved before adding the endpoint term is valid
after increasing the argument of the cube and rounding up. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.CubicQuotient

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_upper (A L Z B m k a : PTm n)
    (hz : Γ ⊢[PRAAx] le one Z) (hb : Γ ⊢[PRAAx] le one B)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] le (m*k*(Z*Z*Z)*a) (A*(L*L*L))) :
    Γ ⊢[PRAAx] le a (upper A L Z B m k) := by
  let V := B*Z
  have hv := Common.one_le_mul _ _ hb hz
  have he : Γ ⊢[PRAAx] le one (m*k*(V*V*V)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hk)
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hv hv) hv)
  have add : Γ ⊢[PRAAx] le (B*L) (B*L+Z) := le_add_right _ _
  have cube := Common.mul_le_mul (Common.mul_le_mul add add) add
  unfold upper
  refine le_trans (Division.le_quo_of_mul_le (Common.pos_of_one_le he) ?_) (le_succ_self _)
  ipra_le [V] 𝔞 (B*B*B)*sl fit + 𝔞 A*sl cube

#print axioms le_upper

end LeanProofs.IPRA.Foundations.CubicQuotient
