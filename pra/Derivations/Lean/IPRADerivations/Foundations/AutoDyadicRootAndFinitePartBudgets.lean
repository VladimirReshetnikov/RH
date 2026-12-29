import IPRADerivations.Foundations.DyadicCapAndDualRecoveryBudgets

/-! # Automatic dyadic-root and finite-part logarithm shift budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`) for
finite-part logarithm shifts, dyadic-root harmonic price bounds, and cleared
valuation-sum equalities:
- `zle_add_of_sub_le_right`
- `zle_of_lower_sub_le`
- `zle_root_price_of_cap_le`
- `zle_mul_sub_of_le_add_shift`
- `zle_of_neg_mul_eq_mul_sum`
- `zle_of_neg_mul_eq_mul_sum_zero` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.AutoDyadicRootAndFinitePartBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `W * (b - a) ≤ W * (c + 2) → W * a ≤ A → W * b ≤ A + W * (c + 2)` in `ZT n`. -/
theorem zle_add_of_sub_le_right (W : PTm n) (a b c A : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat W * (b - a)) (ZT.ofNat W * (c + ZT.ofNat two)))
    (ha : Γ ⊢[PRAAx] zle (ZT.ofNat W * a) A) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * b) (A + ZT.ofNat W * (c + ZT.ofNat two)) := by
  ipra_zle zsl h + zsl ha

/-- `W * (c - 4) ≤ W * (b - a) → W * b ≤ B → W * a ≤ B - W * (c - 4)` in `ZT n`. -/
theorem zle_of_lower_sub_le (W : PTm n) (a b c B : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat W * (c - ZT.ofNat (num 4))) (ZT.ofNat W * (b - a)))
    (hb : Γ ⊢[PRAAx] zle (ZT.ofNat W * b) B) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * a) (B - ZT.ofNat W * (c - ZT.ofNat (num 4))) := by
  ipra_zle zsl h + zsl hb

/-- Transitivity for dyadic-root harmonic price bounds. -/
theorem zle_root_price_of_cap_le (k d : PTm n) (A a B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat k * (A - ZT.ofNat d)) (a + ZT.ofNat (k * (two * d + num 6))))
    (h2 : Γ ⊢[PRAAx] zle (a + ZT.ofNat (k * (two * d + num 6))) B) :
    Γ ⊢[PRAAx] zle (ZT.ofNat k * (A - ZT.ofNat d)) B := by
  ipra_zle zsl h1 + zsl h2

/-- `k * (A - d) ≤ B → k * A ≤ B + k * d` in `ZT n`. -/
theorem zle_mul_sub_of_le_add_shift (k d : PTm n) (A B : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat k * (A - ZT.ofNat d)) B) :
    Γ ⊢[PRAAx] zle (ZT.ofNat k * A) (B + ZT.ofNat (k * d)) := by
  ipra_zle zsl h

/-- `-((h_deg * P) * v) = e * s → e * s ≤ B → -((h_deg * P) * v) ≤ B` in `ZT n`. -/
theorem zle_of_neg_mul_eq_mul_sum (h_deg P e : PTm n) (v s B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h_deg * P) * v)) (ZT.ofNat e * s))
    (hs : Γ ⊢[PRAAx] zle (ZT.ofNat e * s) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (h_deg * P) * v)) B :=
  IntOrder.zle_congr (ZT.toZ_eq heq).symm rfl hs

/-- `-((h_deg * P) * v) = e * s → e * s ≤ 0 → -((h_deg * P) * v) ≤ 0` in `ZT n`. -/
theorem zle_of_neg_mul_eq_mul_sum_zero (h_deg P e : PTm n) (v s : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h_deg * P) * v)) (ZT.ofNat e * s))
    (hs : Γ ⊢[PRAAx] zle (ZT.ofNat e * s) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (h_deg * P) * v)) (ZT.ofNat zero) :=
  IntOrder.zle_congr (ZT.toZ_eq heq).symm rfl hs

#print axioms zle_add_of_sub_le_right
#print axioms zle_of_lower_sub_le
#print axioms zle_root_price_of_cap_le
#print axioms zle_mul_sub_of_le_add_shift
#print axioms zle_of_neg_mul_eq_mul_sum
#print axioms zle_of_neg_mul_eq_mul_sum_zero

end LeanProofs.IPRA.Foundations.AutoDyadicRootAndFinitePartBudgets
