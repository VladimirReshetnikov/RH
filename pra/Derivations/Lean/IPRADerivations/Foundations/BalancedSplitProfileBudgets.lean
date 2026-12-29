import IPRADerivations.Foundations.ShortLongSplitRankBudgets

/-! # Balanced-profile, split-diagonal, and relative-norm valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for bounding negated scaled
valuations across balanced local profiles, split-diagonal valuations, relative
norm lower bounds, and quotient-norm differences:
- `zle_neg_mul_of_lower_le`
- `zle_neg_mul_of_lower_trans`
- `zle_neg_mul_of_eq_trans`
- `zle_neg_mul_of_zero_le_mul`
- `zt_neg_mul_sub_eq`
- `zle_neg_mul_sub_of_eq` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.BalancedSplitProfileBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `m * c ≤ v → -(S_sc * v) ≤ -((S_sc * m) * c)` in `ZT n`. -/
theorem zle_neg_mul_of_lower_le (S_sc m : PTm n) (c v : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat m * c) v) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (-(ZT.ofNat (S_sc * m) * c)) := by
  ipra_zle 𝔞 S_sc * zsl h

/-- `m * c ≤ v → -((S_sc * m) * c) ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_lower_trans (S_sc m : PTm n) (c v B : ZT n)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat m * c) v)
    (hB : Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * c)) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  ipra_zle 𝔞 S_sc * zsl hv + zsl hB

/-- `v = w → -(S_sc * w) ≤ C → C ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_trans (S_sc : PTm n) (v w C B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq v w)
    (h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * w)) C)
    (h2 : Γ ⊢[PRAAx] zle C B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  have heq' : ZT.toZ Γ (-(ZT.ofNat S_sc * w)) = ZT.toZ Γ (-(ZT.ofNat S_sc * v)) := by
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq heq]
  exact IntOrder.zle_congr heq' rfl (by ipra_zle zsl h1 + zsl h2)

/-- `0 ≤ c → -((S_sc * m) * c) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_of_zero_le_mul (S_sc m : PTm n) (c : ZT n)
    (hc : Γ ⊢[PRAAx] zle (ZT.ofNat zero) c) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (S_sc * m) * c)) (ZT.ofNat zero) := by
  ipra_zle 𝔞 (S_sc * m) * zsl hc

/-- `-(S_sc * (a - b)) = S_sc * (b - a)` in `ZT n`. -/
theorem zt_neg_mul_sub_eq (S_sc : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat S_sc * (a - b))) (ZT.ofNat S_sc * (b - a)) := by
  apply ZT.derive
  rw [ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_sub]
  ring

/-- `v = a - b → S_sc * (b - a) ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_sub_of_eq (S_sc : PTm n) (v a b B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq v (a - b))
    (hle : Γ ⊢[PRAAx] zle (ZT.ofNat S_sc * (b - a)) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  have heq' : ZT.toZ Γ (ZT.ofNat S_sc * (b - a)) = ZT.toZ Γ (-(ZT.ofNat S_sc * v)) := by
    rw [ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq heq, ZT.toZ_sub, ZT.toZ_sub]
    ring
  exact IntOrder.zle_congr heq' rfl hle

#print axioms zle_neg_mul_of_lower_le
#print axioms zle_neg_mul_of_lower_trans
#print axioms zle_neg_mul_of_eq_trans
#print axioms zle_neg_mul_of_zero_le_mul
#print axioms zt_neg_mul_sub_eq
#print axioms zle_neg_mul_sub_of_eq

end LeanProofs.IPRA.Foundations.BalancedSplitProfileBudgets
