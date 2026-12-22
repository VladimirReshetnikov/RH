import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales
import IPRADerivations.Core.OrderTactics

/-! # Arithmetic consequences of the exponential scale equations

The relations `D = (p−1) C` and `p+1+I = D+C` imply
`p(C−1) = I+1`. In particular `C ≥ 2` and `D ≥ 2`, so the
assumption `I ≤ D` gives `2(I+1) ≤ 3D`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales

open_ipra
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_left one_le_of_mul_right)

variable {k : ℕ} {Γ : List (Fm PTm k)} {p D I C : PTm k}

theorem scale_excess (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] p*monus C one ≐ succ I ⋏ le two D := by
  have pos := le_congr (.eqRefl _) h.andE₂.andE₁ h.andE₁
  have unit := one_le_of_mul_left pos
  have hp := le_trans unit (Common.monus_le_self p one)
  have hc := one_le_of_mul_right pos
  have eq : Γ ⊢[PRAAx] p*monus C one ≐ succ I := by
    ipra_lc 𝔞 C*natEq (eq_add_of_le hp) - 𝔞 p*natEq (eq_add_of_le hc) -
      natEq h.andE₂.andE₁ - natEq h.andE₂.andE₂
  have excess := one_le_of_mul_right (le_congr (.eqRefl _) eq.eqSymm (Common.one_le_succ I))
  have twoC : Γ ⊢[PRAAx] le two C :=
    le_congr (by ipra_ring) (eq_add_of_le hc).eqSymm (add_le_add_left one excess)
  exact .andI eq (le_congr (one_mul _) h.andE₂.andE₁.eqSymm (Common.mul_le_mul unit twoC))

theorem rate_bounds (hI : Γ ⊢[PRAAx] le I D) (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] p*monus C one ≐ succ I ⋏ le (two*succ I) (num 3*D) := by
  have sc := scale_excess h
  exact .andI sc.andE₁ (by ipra_le 2*sl hI + sl sc.andE₂)

#print axioms scale_excess
#print axioms rate_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
