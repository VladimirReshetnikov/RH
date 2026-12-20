import IPRADerivations.Core.Order

/-! # Bounds for translated indices

Translate and cancel a common offset, then recover a bounded index by
truncated subtraction. These rules apply to finite coproducts and matrix blocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Order

open LeanProofs.ConciseIPRA
open ConciseIPRA.PTm (zero succ)
open PTm (monus)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr h.eqSymm (.eqRefl b) (le_refl b)

theorem zero_lt_one : Γ ⊢[PRAAx] lt (zero : PTm n) (succ zero) :=
  le_refl (succ zero)

/-- The only natural index below one is zero. -/
theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a (succ zero)) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (le_of_lt_succ h) (zero_le a)

theorem lt_trans {a b c : PTm n} (hab : Γ ⊢[PRAAx] lt a b) (hbc : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

/-- A bound still holds when the interval is extended on the right. -/
theorem lt_add_right {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt a (b + c) :=
  lt_of_lt_of_le h (le_add_right b c)

/-- Translate a strict bound by a common offset. -/
theorem add_lt_add_left {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (c + a) (c + b) :=
  le_congr (add_succ c a) (.eqRefl _) (add_le_add_left c h)

/-- Cancel a common offset in a strict comparison. -/
theorem lt_of_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt (c + a) (c + b)) :
    Γ ⊢[PRAAx] lt a b :=
  le_of_add_le_add_right (le_congr ((add_succ c a).eqSymm.eqTrans (add_comm c (succ a)))
    (add_comm c b) h)

/-- An index in `[p, p + q)` has offset less than `q`. -/
theorem monus_lt_of_le_of_lt_add {p q i : PTm n}
    (hp : Γ ⊢[PRAAx] le p i) (hi : Γ ⊢[PRAAx] lt i (p + q)) :
    Γ ⊢[PRAAx] lt (monus i p) q :=
  lt_of_add_lt_add_left (lt_congr (eq_add_of_le hp) (.eqRefl _) hi)

/-- The block starting at `r * h` fits inside `u` consecutive blocks of width `h`. -/
theorem mul_add_le_mul_of_lt {r u h : PTm n} (hr : Γ ⊢[PRAAx] lt r u) :
    Γ ⊢[PRAAx] le (r * h + h) (u * h) :=
  le_congr (succ_mul r h) (.eqRefl _) (mul_le_mul_right h hr)

#print axioms le_of_eq
#print axioms mul_add_le_mul_of_lt
#print axioms zero_lt_one
#print axioms eq_zero_of_lt_one
#print axioms lt_trans
#print axioms lt_add_right
#print axioms add_lt_add_left
#print axioms lt_of_add_lt_add_left
#print axioms monus_lt_of_le_of_lt_add

end LeanProofs.IPRA.Order
