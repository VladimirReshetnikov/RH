import IPRADerivations.Foundations.ScaledFamilyAndQuotientBudgets

/-! # Dyadic factor-cap, polynomial dual recovery, and local norm lower-bound budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`) for
combining dyadic unit-normalized factor caps with cross-multiplied ratios and
monic norm lower bounds:
- `mul_le_of_mul_le_one_and_cross`
- `zle_neg_mul_of_deg_lower_and_le`
- `zle_neg_mul_zero_of_deg_lower`
- `zle_neg_mul_of_nonneg_deg_lower`
- `one_le_mul_of_pair_and_right`
- `le_mul_cross_of_le_left` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.DyadicCapAndDualRecoveryBudgets

open_ipra
open LeanProofs.IPRA.Foundations.ExactEmbeddingCapBudgets
  (mul_le_of_ratio_le_and_cross_le one_le_mul_pair_nat)
open LeanProofs.IPRA.Foundations.ScaledFamilyAndQuotientBudgets
  (mul_le_of_le_one_and_ratio_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Combine a unit factor bound, a ratio bound, and a cross-multiplication step. -/
theorem mul_le_of_mul_le_one_and_cross (x y U_src V_src U_tgt V_tgt d1 d2 : PTm n)
    (hV : Γ ⊢[PRAAx] le one V_src)
    (h1 : Γ ⊢[PRAAx] le (x * one) (one * d1))
    (h2 : Γ ⊢[PRAAx] le (y * V_src) (U_src * d2))
    (h3 : Γ ⊢[PRAAx] le (U_src * V_tgt) (U_tgt * V_src)) :
    Γ ⊢[PRAAx] le ((x * y) * V_tgt) (U_tgt * (d1 * d2)) :=
  mul_le_of_ratio_le_and_cross_le (x * y) U_src V_src U_tgt V_tgt (d1 * d2) hV
    (mul_le_of_le_one_and_ratio_le x y U_src V_src d1 d2 h1 h2) h3

/-- `m * w ≤ v → -((S_sc * m) * w) ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_deg_lower_and_le (S_sc m : PTm n) (w v B : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat m * w) v)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * w)) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  ipra_zle 𝔞 S_sc * zsl h1 + zsl h2

/-- `m * w ≤ v → -((S_sc * m) * w) ≤ 0 → -(S_sc * v) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_zero_of_deg_lower (S_sc m : PTm n) (w v : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat m * w) v)
    (h2 : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * w)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat zero) := by
  ipra_zle 𝔞 S_sc * zsl h1 + zsl h2

/-- `m * w ≤ v → 0 ≤ w → -(S_sc * v) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_of_nonneg_deg_lower (S_sc m : PTm n) (w v : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat m * w) v)
    (hw : Γ ⊢[PRAAx] zle (ZT.ofNat zero) w) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat zero) := by
  ipra_zle 𝔞 S_sc * zsl h1 + 𝔞 (S_sc * m) * zsl hw

/-- `1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ (a * b) * c` in `PTm n`. -/
theorem one_le_mul_of_pair_and_right (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le one ((a * b) * c) :=
  one_le_mul_pair_nat (a * b) c (one_le_mul_pair_nat a b ha hb) hc

/-- `a ≤ b → b * c ≤ d → a * c ≤ d` in `PTm n`. -/
theorem le_mul_cross_of_le_left (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le (b * c) d) :
    Γ ⊢[PRAAx] le (a * c) d := by
  ipra_le 𝔞 c * sl h1 + sl h2

#print axioms mul_le_of_mul_le_one_and_cross
#print axioms zle_neg_mul_of_deg_lower_and_le
#print axioms zle_neg_mul_zero_of_deg_lower
#print axioms zle_neg_mul_of_nonneg_deg_lower
#print axioms one_le_mul_of_pair_and_right
#print axioms le_mul_cross_of_le_left

end LeanProofs.IPRA.Foundations.DyadicCapAndDualRecoveryBudgets
