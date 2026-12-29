import IPRADerivations.Foundations.ComputedRadiusAndBasisIndexBudgets

/-! # Exact embedding cap, flat-norm, and convolution valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for transporting exact
embedding-cap ratio bounds and combining additive valuation bounds:
- `mul_le_of_ratio_le_and_cross_le`
- `mul_le_cross_trans`
- `one_le_mul_pair_nat`
- `zle_neg_mul_of_eq_add_val`
- `zle_neg_mul_of_add_upper_bounds`
- `zle_neg_mul_of_mul_le_and_sum_le` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `x * V_src ≤ U_src * d → U_src * V_tgt ≤ U_tgt * V_src → x * V_tgt ≤ U_tgt * d`
for `1 ≤ V_src`. -/
theorem mul_le_of_ratio_le_and_cross_le (x U_src V_src U_tgt V_tgt d : PTm n)
    (hV : Γ ⊢[PRAAx] le one V_src)
    (h1 : Γ ⊢[PRAAx] le (x * V_src) (U_src * d))
    (h2 : Γ ⊢[PRAAx] le (U_src * V_tgt) (U_tgt * V_src)) :
    Γ ⊢[PRAAx] le (x * V_tgt) (U_tgt * d) := by
  apply Common.mul_cancel_le hV
  ipra_le 𝔞 V_tgt * sl h1 + 𝔞 d * sl h2

/-- Cross-multiplication transitivity: `a * d ≤ b * c → b * f ≤ e * d → a * f ≤ e * c`
for `1 ≤ d`. -/
theorem mul_le_cross_trans (a b c d e f : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (h1 : Γ ⊢[PRAAx] le (a * d) (b * c))
    (h2 : Γ ⊢[PRAAx] le (b * f) (e * d)) :
    Γ ⊢[PRAAx] le (a * f) (e * c) := by
  apply Common.mul_cancel_le hd
  ipra_le 𝔞 f * sl h1 + 𝔞 c * sl h2

/-- `1 ≤ a → 1 ≤ b → 1 ≤ a * b` in `PTm n`. -/
theorem one_le_mul_pair_nat (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := by
  ipra_le 𝔞 one * sl ha + 𝔞 a * sl hb

/-- `y = v1 + v2 → -(S_sc * v1) - S_sc * v2 ≤ B → -(S_sc * y) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_add_val (S_sc : PTm n) (y v1 v2 B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq y (v1 + v2))
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v1) - ZT.ofNat S_sc * v2) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * y)) B := by
  have heq' :
      ZT.toZ Γ (-(ZT.ofNat S_sc * v1) - ZT.ofNat S_sc * v2) =
      ZT.toZ Γ (-(ZT.ofNat S_sc * y)) := by
    rw [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
      ZT.toZ_eq heq, ZT.toZ_add]
    ring
  exact IntOrder.zle_congr heq' rfl hB

/-- `y = v1 + v2 → -(S_sc * v1) ≤ B1 → -(S_sc * v2) ≤ B2 → B1 + B2 ≤ B → -(S_sc * y) ≤ B`. -/
theorem zle_neg_mul_of_add_upper_bounds (S_sc : PTm n) (y v1 v2 B1 B2 B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq y (v1 + v2))
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v1)) B1)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v2)) B2)
    (hB : Γ ⊢[PRAAx] zle (B1 + B2) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * y)) B := by
  have hsum : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v1) - ZT.ofNat S_sc * v2) B := by
    ipra_zle zsl h1 + zsl h2 + zsl hB
  exact zle_neg_mul_of_eq_add_val S_sc y v1 v2 B heq hsum

/-- `-(S_sc * v) ≤ m * e → m * e ≤ B1 + B2 → B1 + B2 ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_mul_le_and_sum_le (S_sc m : PTm n) (v e B1 B2 B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat m * e))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat m * e) (B1 + B2))
    (h3 : Γ ⊢[PRAAx] zle (B1 + B2) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  ipra_zle zsl h1 + zsl h2 + zsl h3

#print axioms mul_le_of_ratio_le_and_cross_le
#print axioms mul_le_cross_trans
#print axioms one_le_mul_pair_nat
#print axioms zle_neg_mul_of_eq_add_val
#print axioms zle_neg_mul_of_add_upper_bounds
#print axioms zle_neg_mul_of_mul_le_and_sum_le

end LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
