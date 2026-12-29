import IPRADerivations.Foundations.AddressedDictionaryBudgets

/-! # Short/long split-rank valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for direct short/long
split-rank Gram certificates:
- `zle_rank_double_scale`
- `zle_rank_double_trans`
- `le_add_self_right_nat`
- `le_succ_of_le_nat`
- `one_le_add_left_nat`
- `zt_mul_rank_double_comm` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ShortLongSplitRankBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `a ≤ b → (S_sc * (r + r)) * a ≤ (S_sc * (r + r)) * b` in `ZT n`. -/
theorem zle_rank_double_scale (S_sc r : PTm n) (a b : ZT n)
    (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S_sc * (r + r)) * a) (ZT.ofNat (S_sc * (r + r)) * b) := by
  ipra_zle 𝔞 (S_sc * (r + r)) * zsl h

/-- `a ≤ b → (S_sc * (r + r)) * b ≤ g → (S_sc * (r + r)) * a ≤ g` in `ZT n`. -/
theorem zle_rank_double_trans (S_sc r : PTm n) (a b g : ZT n)
    (hab : Γ ⊢[PRAAx] zle a b)
    (hbg : Γ ⊢[PRAAx] zle (ZT.ofNat (S_sc * (r + r)) * b) g) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S_sc * (r + r)) * a) g := by
  ipra_zle 𝔞 (S_sc * (r + r)) * zsl hab + zsl hbg

/-- `r ≤ r + r` on `PTm n`. -/
theorem le_add_self_right_nat (r : PTm n) :
    Γ ⊢[PRAAx] le r (r + r) := by
  ipra_le!

/-- `a ≤ b → a ≤ succ b` on `PTm n`. -/
theorem le_succ_of_le_nat (a b : PTm n)
    (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le a (succ b) :=
  le_trans h (le_succ_self b)

/-- `1 ≤ a → 1 ≤ a + b` on `PTm n`. -/
theorem one_le_add_left_nat (a b : PTm n)
    (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (a + b) := by
  ipra_le! with [h]

/-- `(S_sc * (r + r)) * u = u * (S_sc * (r + r))` in `ZT n`. -/
theorem zt_mul_rank_double_comm (S_sc r : PTm n) (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (S_sc * (r + r)) * u) (u * ZT.ofNat (S_sc * (r + r))) := by
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_mul]
  ring

#print axioms zle_rank_double_scale
#print axioms zle_rank_double_trans
#print axioms le_add_self_right_nat
#print axioms le_succ_of_le_nat
#print axioms one_le_add_left_nat
#print axioms zt_mul_rank_double_comm

end LeanProofs.IPRA.Foundations.ShortLongSplitRankBudgets
