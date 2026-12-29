import IPRADerivations.Foundations.FrameSelectionWeightBudgets

/-! # Scaled right-change and split-auxiliary valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for balancing signed
valuation shifts across non-integral right changes and split auxiliary buffers:
- `zt_neg_sub_neg_sub_cancel`, `zt_add_sub_comm_cancel`, `zt_sub_zero_eq`
- `zt_zero_sub_eq_neg`, `zle_sub_of_add_le_comm`, `zle_of_eq_and_le` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ScaledChangeAndSplitAuxBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(-a) - (-a - b) = b` in `ZT n`. -/
theorem zt_neg_sub_neg_sub_cancel (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((-a) - (-a - b)) b := by
  apply ZT.derive
  rw [ZT.toZ_sub, ZT.toZ_sub, ZT.toZ_neg]
  ring

/-- `v + (u - v) = u` in `ZT n`. -/
theorem zt_add_sub_comm_cancel (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (v + (u - v)) u := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_sub]
  ring

/-- `u - 0 = u` in `ZT n`. -/
theorem zt_sub_zero_eq (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (u - ZT.ofNat zero) u := by
  apply ZT.derive
  rw [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `0 - u = -u` in `ZT n`. -/
theorem zt_zero_sub_eq_neg (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero - u) (-u) := by
  apply ZT.derive
  rw [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `v + u ≤ w → u ≤ w - v` in `ZT n`. -/
theorem zle_sub_of_add_le_comm (u v w : ZT n)
    (h : Γ ⊢[PRAAx] zle (v + u) w) :
    Γ ⊢[PRAAx] zle u (w - v) := by
  ipra_zle zsl h

/-- `a = b → b ≤ c → a ≤ c` in `ZT n`. -/
theorem zle_of_eq_and_le (a b c : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq a b)
    (hle : Γ ⊢[PRAAx] zle b c) :
    Γ ⊢[PRAAx] zle a c :=
  IntOrder.zle_congr (ZT.toZ_eq heq).symm rfl hle

#print axioms zt_neg_sub_neg_sub_cancel
#print axioms zt_add_sub_comm_cancel
#print axioms zt_sub_zero_eq
#print axioms zt_zero_sub_eq_neg
#print axioms zle_sub_of_add_le_comm
#print axioms zle_of_eq_and_le

end LeanProofs.IPRA.Foundations.ScaledChangeAndSplitAuxBudgets
