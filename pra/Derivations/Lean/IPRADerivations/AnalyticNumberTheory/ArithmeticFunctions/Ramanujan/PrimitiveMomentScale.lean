import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitiveMomentComparison

/-! # Both moment comparisons at the supplied scale

Replace the fixed multiplier from the Jordan totient calculation
by the sum of the first two numerators. The two inequalities then
share the same scale E, even when E has extra factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PrimitiveMoments.Initial

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N E u v w x y z : PTm n}

theorem compare_scaled (h : Initial Γ N E u v w) (hx : Γ ⊢[PRAAx] le one x)
    (hy : Γ ⊢[PRAAx] le one y) (xy : Γ ⊢[PRAAx] le (v*x) (u*y))
    (yz : Γ ⊢[PRAAx] le (w*y) (v*z)) :
    Γ ⊢[PRAAx] lt ((u+v)*x) (E*(x+two*y+z)) ⋏ lt (v*x+u*y) (E*(two*(y+z))) := by
  have p := h.compare hx hy xy yz
  refine .andI ?_ ?_
  · apply Order.lt_of_mul_lt_mul_left (c := denom)
    ipra_le 𝔞 E * sl p.andE₁ + sl h.positive with -𝔞 x * natEq h.second
  · ipra_le sl p.andE₂

#print axioms compare_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PrimitiveMoments.Initial
