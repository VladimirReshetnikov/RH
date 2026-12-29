import IPRADerivations.Foundations.BalancedSplitProfileBudgets

/-! # Computed-radius archimedean, power-basis, and two-sided index budgets

Pure `Foundations/` helpers at arbitrary arity `n` for lifting computed-radius
archimedean bounds and combining power-basis, index-loss, and two-sided index
valuation bounds:
- `mul_le_of_mul_one_le_and_mul_le`
- `zle_neg_mul_of_mul_le_and_le`
- `zle_neg_mul_zero_of_mul_le`
- `zle_neg_mul_of_eq_mul_nat`
- `zle_neg_mul_of_eq_add_mul_nat`
- `zle_upper_of_le_add_nat` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ComputedRadiusAndBasisIndexBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `x * 1 ≤ B * d → B * V ≤ U → x * V ≤ U * d` in `PTm n`. -/
theorem mul_le_of_mul_one_le_and_mul_le (x B U V d : PTm n)
    (h1 : Γ ⊢[PRAAx] le (x * one) (B * d))
    (h2 : Γ ⊢[PRAAx] le (B * V) U) :
    Γ ⊢[PRAAx] le (x * V) (U * d) := by
  ipra_le 𝔞 V * sl h1 + 𝔞 d * sl h2

/-- `-(S_sc * v) ≤ m * e → m * e ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_mul_le_and_le (S_sc m : PTm n) (v e B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat m * e))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  ipra_zle zsl h1 + zsl h2

/-- `-(S_sc * v) ≤ m * e → m * e ≤ 0 → -(S_sc * v) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_zero_of_mul_le (S_sc m : PTm n) (v e : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat m * e))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat zero) := by
  ipra_zle zsl h1 + zsl h2

/-- `y = m * v → -((S_sc * m) * v) ≤ B → -(S_sc * y) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_mul_nat (S_sc m : PTm n) (y v B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq y (ZT.ofNat m * v))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * v)) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * y)) B := by
  have heq' : ZT.toZ Γ (-(ZT.ofNat (S_sc * m) * v)) = ZT.toZ Γ (-(ZT.ofNat S_sc * y)) := by
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq heq,
      ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  exact IntOrder.zle_congr heq' rfl hB

/-- `y = x + (2 * m) * v → -(S_sc * x) - (S_sc * (2 * m)) * v ≤ B → -(S_sc * y) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_add_mul_nat (S_sc m : PTm n) (y x v B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq y (x + ZT.ofNat (two * m) * v))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * x) - ZT.ofNat (S_sc * (two * m)) * v) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * y)) B := by
  have heq' :
      ZT.toZ Γ (-(ZT.ofNat S_sc * x) - ZT.ofNat (S_sc * (two * m)) * v) =
      ZT.toZ Γ (-(ZT.ofNat S_sc * y)) := by
    rw [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
      ZT.toZ_eq heq, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat,
      Q.mk_mul, map_mul]
    ring
  exact IntOrder.zle_congr heq' rfl hB

/-- `y ≤ x + c → x + c ≤ B → y ≤ B` in `ZT n`. -/
theorem zle_upper_of_le_add_nat (y x : ZT n) (c : PTm n) (B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle y (x + ZT.ofNat c))
    (h2 : Γ ⊢[PRAAx] zle (x + ZT.ofNat c) B) :
    Γ ⊢[PRAAx] zle y B := by
  ipra_zle zsl h1 + zsl h2

#print axioms mul_le_of_mul_one_le_and_mul_le
#print axioms zle_neg_mul_of_mul_le_and_le
#print axioms zle_neg_mul_zero_of_mul_le
#print axioms zle_neg_mul_of_eq_mul_nat
#print axioms zle_neg_mul_of_eq_add_mul_nat
#print axioms zle_upper_of_le_add_nat

end LeanProofs.IPRA.Foundations.ComputedRadiusAndBasisIndexBudgets
