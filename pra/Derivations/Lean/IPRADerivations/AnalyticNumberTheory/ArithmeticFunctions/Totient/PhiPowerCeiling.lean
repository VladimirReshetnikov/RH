import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Bounding a modulus by a power bound on its totient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Totient

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N a x : PTm n}

theorem modulus_le_power (hx : Γ ⊢[PRAAx] le two x)
    (h : Γ ⊢[PRAAx] le (phi N) (pw x a)) :
    Γ ⊢[PRAAx] le N (pw x (succ (a+a))) := by
  have pair := le_congr (.eqRefl _) (pw_add x a a).eqSymm (Common.mul_le_mul h h)
  exact le_trans (PhiLower.phi_lower_at N) (le_congr (mul_comm _ _)
    (pw_succ x (a+a)).eqSymm (Common.mul_le_mul pair hx))

#print axioms modulus_le_power

end LeanProofs.IPRA.AnalyticNumberTheory.Totient
