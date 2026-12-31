import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Foundations.DyadicSize

/-! # A binary size bound for powers of self powers

For u ≤ x^a, the cost of raising u to u is at most ax·u bits.
A further exponent d with ad ≤ x therefore fits in x^(a+2) bits.
The bound also holds at u = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.DyadicSize

open_ipra
open DyadicGain (amplitude_absorb)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x a u d : PTm n}

theorem self_power_bound (hu : Γ ⊢[PRAAx] le u (pw x a)) (hd : Γ ⊢[PRAAx] le (a*d) x) :
    Γ ⊢[PRAAx] le (pw (pw u u) d) (pw two (pw x (succ (succ a)))) := by
  have base := le_trans hu (le_congr (.eqRefl _) (pw_pow two x a) (pw_le_pw a (amplitude_absorb x)))
  have size : Γ ⊢[PRAAx] le (x*a*(u*d)) (pw x (succ (succ a))) := by
    have expand := (pw_succ (Γ := Γ) x (succ a)).eqTrans (congrMul (pw_succ x a) (.eqRefl x))
    exact le_congr (by ipra_ring) expand.eqSymm (mul_le_mul_right x (Common.mul_le_mul hu hd))
  exact le_trans (le_congr (pw_pow u u d).eqSymm (pw_pow _ _ _) (pw_le_pw (u*d) base))
    (pw_le_pw_exp Common.one_le_two size)

#print axioms self_power_bound

end LeanProofs.IPRA.Foundations.DyadicSize
