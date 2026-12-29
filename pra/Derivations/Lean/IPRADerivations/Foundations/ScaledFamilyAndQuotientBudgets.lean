import IPRADerivations.Foundations.ExactEmbeddingCapBudgets

/-! # Scaled-family normalization, restored product, and monic quotient budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`) for
transporting unit-normalized packed family caps, restored dyadic product
valuations, and monic quotient weights:
- `mul_le_of_le_one_and_ratio_le`
- `zle_neg_mul_of_eq_add_nat_mul`
- `zle_neg_mul_of_add_nat_mul_bounds`
- `zle_add_mul_of_le_right`
- `zle_neg_mul_of_mul_eq_add`
- `le_mul_of_le_left_and_le_right` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ScaledFamilyAndQuotientBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `x * 1 ≤ 1 * d1 → y * V ≤ U * d2 → (x * y) * V ≤ U * (d1 * d2)` in `PTm n`. -/
theorem mul_le_of_le_one_and_ratio_le (x y U V d1 d2 : PTm n)
    (h1 : Γ ⊢[PRAAx] le (x * one) (one * d1))
    (h2 : Γ ⊢[PRAAx] le (y * V) (U * d2)) :
    Γ ⊢[PRAAx] le ((x * y) * V) (U * (d1 * d2)) := by
  ipra_le 𝔞 (y * V) * sl h1 + 𝔞 d1 * sl h2

/-- `y = v1 + m * v2 → -(S_sc * v1) - (S_sc * m) * v2 ≤ B → -(S_sc * y) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_add_nat_mul (S_sc m : PTm n) (y v1 v2 B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq y (v1 + ZT.ofNat m * v2))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v1) - ZT.ofNat (S_sc * m) * v2) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * y)) B := by
  have heq' :
      ZT.toZ Γ (-(ZT.ofNat S_sc * v1) - ZT.ofNat (S_sc * m) * v2) =
      ZT.toZ Γ (-(ZT.ofNat S_sc * y)) := by
    rw [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
      ZT.toZ_eq heq, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat,
      Q.mk_mul, map_mul]
    ring
  exact IntOrder.zle_congr heq' rfl hB

/-- `y = v1 + m * v2 → -(S_sc * v1) ≤ B1 → -((S_sc * m) * v2) ≤ B2 → B1 + B2 ≤ B → -(S_sc * y) ≤ B`. -/
theorem zle_neg_mul_of_add_nat_mul_bounds (S_sc m : PTm n) (y v1 v2 B1 B2 B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq y (v1 + ZT.ofNat m * v2))
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v1)) B1)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * v2)) B2)
    (hB : Γ ⊢[PRAAx] zle (B1 + B2) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * y)) B := by
  have hsum : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v1) - ZT.ofNat (S_sc * m) * v2) B := by
    ipra_zle zsl h1 + zsl h2 + zsl hB
  exact zle_neg_mul_of_eq_add_nat_mul S_sc m y v1 v2 B heq hsum

/-- `d1 ≤ d2 → k * a + d2 ≤ q → k * a + d1 ≤ q` in `ZT n`. -/
theorem zle_add_mul_of_le_right (k : PTm n) (a d1 d2 q : ZT n)
    (hd : Γ ⊢[PRAAx] zle d1 d2)
    (hq : Γ ⊢[PRAAx] zle (ZT.ofNat k * a + d2) q) :
    Γ ⊢[PRAAx] zle (ZT.ofNat k * a + d1) q := by
  ipra_zle zsl hd + zsl hq

/-- `a + m * c = b + d → -(S_sc * a) - (S_sc * m) * c ≤ B → -(S_sc * (b + d)) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_mul_eq_add (S_sc m : PTm n) (a b c d B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq (a + ZT.ofNat m * c) (b + d))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * a) - ZT.ofNat (S_sc * m) * c) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * (b + d))) B := by
  have heq' :
      ZT.toZ Γ (-(ZT.ofNat S_sc * a) - ZT.ofNat (S_sc * m) * c) =
      ZT.toZ Γ (-(ZT.ofNat S_sc * (b + d))) := by
    rw [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
      ← ZT.toZ_eq heq, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat,
      Q.mk_mul, map_mul]
    ring
  exact IntOrder.zle_congr heq' rfl hB

/-- `a ≤ b → c ≤ d → a * c ≤ b * d` in `PTm n`. -/
theorem le_mul_of_le_left_and_le_right (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b)
    (h2 : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a * c) (b * d) := by
  ipra_le 𝔞 c * sl h1 + 𝔞 b * sl h2

#print axioms mul_le_of_le_one_and_ratio_le
#print axioms zle_neg_mul_of_eq_add_nat_mul
#print axioms zle_neg_mul_of_add_nat_mul_bounds
#print axioms zle_add_mul_of_le_right
#print axioms zle_neg_mul_of_mul_eq_add
#print axioms le_mul_of_le_left_and_le_right

end LeanProofs.IPRA.Foundations.ScaledFamilyAndQuotientBudgets
