import IPRADerivations.Foundations.ShortColumnShiftBudgets

/-! # Prescribed prime-power-product valuation and ratio budgets

Pure `Foundations/` helpers at arbitrary arity `n` for prescribed rational
scalars and natural-number ratio inequalities:
- `zle_neg_mul_of_eq`, `zle_neg_one_neg_self`, `zle_neg_mul_neg_of_le`
- `le_mul_comm_left`, `le_unit_ratio_of_le`, `le_ratio_scale_right` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.PrescribedProductBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rewrite `v` to `w` inside `-(S * v) ≤ e`. -/
theorem zle_neg_mul_of_eq (S : PTm n) (v w e : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq v w)
    (h : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * w)) e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) e := by
  ipra_zle zsl h with 𝔞 S * ZT.toZ_eq heq

/-- `-(1 * (-e)) ≤ e` in `ZT n`. -/
theorem zle_neg_one_neg_self (e : ZT n) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat one * (-e))) e := by
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat zero) := le_refl _
  ipra_zle zsl hz

/-- From `S * u ≤ e`, deduce `-(S * (-u)) ≤ e`. -/
theorem zle_neg_mul_neg_of_le (S : PTm n) (u e : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat S * u) e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (-u))) e := by
  ipra_zle zsl h

/-- Commute the left factor in `b * a ≤ c * d`. -/
theorem le_mul_comm_left (a b c d : PTm n)
    (h : Γ ⊢[PRAAx] le (b * a) (c * d)) :
    Γ ⊢[PRAAx] le (a * b) (c * d) :=
  le_congr (mul_comm b a) (.eqRefl _) h

/-- Embed `a ≤ b` as a unit-ratio inequality `1 * a ≤ 1 * b`. -/
theorem le_unit_ratio_of_le (a b : PTm n)
    (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (one * a) (one * b) :=
  le_congr (one_mul a).eqSymm (one_mul b).eqSymm h

/-- Scale both sides of a cleared ratio inequality `b * a ≤ c * d` by `k`. -/
theorem le_ratio_scale_right (a b c d k : PTm n)
    (h : Γ ⊢[PRAAx] le (b * a) (c * d)) :
    Γ ⊢[PRAAx] le ((b * k) * a) ((c * k) * d) := by
  ipra_le 𝔞 k * sl h

#print axioms zle_neg_mul_of_eq
#print axioms zle_neg_one_neg_self
#print axioms zle_neg_mul_neg_of_le
#print axioms le_mul_comm_left
#print axioms le_unit_ratio_of_le
#print axioms le_ratio_scale_right

end LeanProofs.IPRA.Foundations.PrescribedProductBudgets
