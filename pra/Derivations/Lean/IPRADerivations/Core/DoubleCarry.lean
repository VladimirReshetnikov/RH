import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OffsetOrder

/-! # Two successive additions modulo N

Reducing after each addition gives the same final residue and the
same total quotient in either order. Only the one-step formulas
require the inputs to lie below the modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Order

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem no_carry {x : PTm n} (h : Γ ⊢[PRAAx] lt x N) :
    Γ ⊢[PRAAx] (quo x N ≐ zero) ⋏ (rem x N ≐ x) :=
  Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ x) h)) h

theorem single_carry {s u : PTm n} (hs : Γ ⊢[PRAAx] lt s N)
    (hu : Γ ⊢[PRAAx] lt u N) (cross : Γ ⊢[PRAAx] le N (s+u)) :
    Γ ⊢[PRAAx] (quo (s+u) N ≐ one) ⋏ (rem (s+u) N ≐ monus (s+u) N) := by
  have hN := Common.pos_of_one_le (le_trans (Common.one_le_succ s) hs)
  have bound := lt_of_lt_of_le (add_lt_add_left s hu) (add_le_add_right N (le_of_lt hs))
  exact div_mod_unique_at hN
    ((eq_add_of_le cross).eqTrans (congrAdd (Common.mul_one_right N).eqSymm (.eqRefl _)))
    (monus_lt_of_le_of_lt_add cross bound)

/-- Reduce the second summand first, retaining its contribution to the quotient. -/
theorem div_mod_add_rem (a x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (quo (a+x) N ≐ quo (a+rem x N) N + quo x N) ⋏
      (rem (a+x) N ≐ rem (a+rem x N) N) := by
  have pos := Common.pos_of_one_le hN
  have outer := div_mod_at (x := a+rem x N) pos
  refine div_mod_unique_at pos ?_ outer.andE₂
  ipra_lc natEq (div_mod_eq x N) + natEq outer.andE₁

/-- Consecutive shifts commute, including the sum of the two carries. -/
theorem double_carry (a s u : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (quo (a+rem (s+u) N) N + quo (s+u) N ≐
      quo (s+rem (a+u) N) N + quo (a+u) N) ⋏
      (rem (a+rem (s+u) N) N ≐ rem (s+rem (a+u) N) N) := by
  have left := div_mod_add_rem a (s+u) hN
  have right := div_mod_add_rem s (a+u) hN
  have e : Γ ⊢[PRAAx] a+(s+u) ≐ s+(a+u) := by ipra_ring
  exact .andI (left.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl N)).eqTrans right.andE₁))
    (left.andE₂.eqSymm.eqTrans ((rem_of_eq e).eqTrans right.andE₂))

#print axioms no_carry
#print axioms single_carry
#print axioms div_mod_add_rem
#print axioms double_carry

end LeanProofs.IPRA.Order
