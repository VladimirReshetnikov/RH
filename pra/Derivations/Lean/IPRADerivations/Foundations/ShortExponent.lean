import IPRADerivations.Foundations.WeightedExponent

/-! # Short powers and the least covering exponent

A power strictly below L has index strictly below the first
covering exponent. When the base is at least L the only such
power is the zeroth power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.LeastExponent

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p L i : PTm n}

theorem short_of_scaled (h : Γ ⊢[PRAAx] lt (one*pw p (succ i)) (p*L)) :
    Γ ⊢[PRAAx] lt (pw p i) L :=
  Order.lt_of_mul_lt_mul_left (lt_congr
    ((one_mul _).eqTrans ((pw_succ p i).eqTrans (mul_comm _ _))) (.eqRefl _) h)

theorem short_exponent_le (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] lt (pw p i) L) :
    Γ ⊢[PRAAx] le (succ i) (leastExponent p L) := by
  ipra_rcases lt_or_le i (leastExponent p L) as below | later with [hp,h]
  · exact below
  exact le_lt_absurd _ (le_trans (least_exponent_found p L hp).andE₁
    (pw_le_pw_exp (le_trans Common.one_le_two hp) later)) h

theorem short_large (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] lt (pw p i) L) (large : Γ ⊢[PRAAx] le L p) :
    Γ ⊢[PRAAx] succ i ≐ one ⋏ leastExponent p L ≐ one := by
  have lo := short_exponent_le hp h
  have hi := le_one_of_le_base large
  exact .andI (le_antisymm (le_trans lo hi) (Common.one_le_succ i))
    (le_antisymm hi (le_trans (Common.one_le_succ i) lo))

#print axioms short_of_scaled
#print axioms short_exponent_le
#print axioms short_large

end LeanProofs.IPRA.Foundations.LeastExponent
