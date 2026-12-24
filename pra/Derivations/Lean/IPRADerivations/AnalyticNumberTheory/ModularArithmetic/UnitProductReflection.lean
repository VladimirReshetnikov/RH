import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection

/-! # Translating a reflected unit residue

The multiplier s may be larger than the modulus. Only the reflected
argument v needs to be a reduced representative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.UnitReflection

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s v : PTm n}

theorem product_right (hN : Γ ⊢[PRAAx] le two N) (hv : Γ ⊢[PRAAx] lt v N)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] rem (s * monus N v) N ≐ monus N (rem (s*v) N) :=
  ipra_chain [rem_of_eq (mul_comm s (monus N v)), product hN hv uv us,
    congrMonus (.eqRefl N) (rem_of_eq (mul_comm v s))]

#print axioms product_right

end LeanProofs.IPRA.AnalyticNumberTheory.UnitReflection
