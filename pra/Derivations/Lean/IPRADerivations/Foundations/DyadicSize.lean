import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Tactic

/-! # Binary size bounds with power exponents

At scale x ≥ 2, multiplying two numbers whose binary logarithms
are bounded by x^a and x^b, with a ≤ b, costs at most x^(b+1).
Raising the first number to an exponent at most x^b costs x^(a+b).
These bounds include zero and require no logarithm operation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.DyadicSize

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {x a b u v : PTm n}

theorem mul_bound (hx : Γ ⊢[PRAAx] le two x) (h : Γ ⊢[PRAAx] le a b)
    (hu : Γ ⊢[PRAAx] le u (pw two (pw x a))) (hv : Γ ⊢[PRAAx] le v (pw two (pw x b))) :
    Γ ⊢[PRAAx] le (u*v) (pw two (pw x (succ b))) := by
  have up := pw_le_pw_exp (le_trans Common.one_le_two hx) h
  have pair := Common.add_le_add up (le_refl (pw x b))
  have room : Γ ⊢[PRAAx] le (pw x b+pw x b) (pw x (succ b)) :=
    le_congr (by ipra_ring) (pw_succ x b).eqSymm (mul_le_mul_left (pw x b) hx)
  exact le_trans (le_congr (.eqRefl _) (pw_add _ _ _).eqSymm (Common.mul_le_mul hu hv))
    (pw_le_pw_exp Common.one_le_two (le_trans pair room))

theorem pow_bound (hu : Γ ⊢[PRAAx] le u (pw two (pw x a))) (hv : Γ ⊢[PRAAx] le v (pw x b)) :
    Γ ⊢[PRAAx] le (pw u v) (pw two (pw x (a+b))) := by
  have cost := le_congr (.eqRefl _) (pw_add x a b).eqSymm (mul_le_mul_left (pw x a) hv)
  exact le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw v hu))
    (pw_le_pw_exp Common.one_le_two cost)

#print axioms mul_bound
#print axioms pow_bound

end LeanProofs.IPRA.Foundations.DyadicSize
