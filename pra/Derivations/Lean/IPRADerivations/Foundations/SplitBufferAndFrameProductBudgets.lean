import IPRADerivations.Foundations.DiagonalSplitAndCorrectionBudgets

/-! # Split-buffer and frame-product valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for complementary signed
valuation cancellation across split auxiliary buffers:
- `zt_neg_zero`, `zt_add_neg_cancel`, `zt_neg_add_cancel`
- `zle_neg_add_of_le`, `zle_add_of_le_sub`, `zle_zero_of_eq_zero` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.SplitBufferAndFrameProductBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `-0 = 0` in `ZT n`. -/
theorem zt_neg_zero :
    Γ ⊢[PRAAx] ZT.eq (-ZT.ofNat zero) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `u + (-u) = 0` in `ZT n`. -/
theorem zt_add_neg_cancel (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (u + (-u)) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `(-u) + u = 0` in `ZT n`. -/
theorem zt_neg_add_cancel (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((-u) + u) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `a + b ≤ c → a ≤ c - b` in `ZT n`. -/
theorem zle_neg_add_of_le (a b c : ZT n)
    (h : Γ ⊢[PRAAx] zle (a + b) c) :
    Γ ⊢[PRAAx] zle a (c - b) := by
  ipra_zle zsl h

/-- `a ≤ c - b → a + b ≤ c` in `ZT n`. -/
theorem zle_add_of_le_sub (a b c : ZT n)
    (h : Γ ⊢[PRAAx] zle a (c - b)) :
    Γ ⊢[PRAAx] zle (a + b) c := by
  ipra_zle zsl h

/-- `u = 0 → 0 ≤ u` in `ZT n`. -/
theorem zle_zero_of_eq_zero (u : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) u :=
  IntOrder.zle_congr rfl (ZT.toZ_eq h).symm (le_refl _)

#print axioms zt_neg_zero
#print axioms zt_add_neg_cancel
#print axioms zt_neg_add_cancel
#print axioms zle_neg_add_of_le
#print axioms zle_add_of_le_sub
#print axioms zle_zero_of_eq_zero

end LeanProofs.IPRA.Foundations.SplitBufferAndFrameProductBudgets
