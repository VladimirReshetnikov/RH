import IPRADerivations.Foundations.SplitBufferAndFrameProductBudgets

/-! # Frame-selection valuation-splitting budgets

Pure `Foundations/` helpers at arbitrary arity `n` for splitting signed
valuation budgets across frame-product selection tables:
- `zt_add_sub_left_cancel`, `zt_add_neg_sub_cancel`, `zt_sub_self_zero`
- `zt_neg_sub_eq_sub_neg`, `le_add_monus_right`, `zle_split_add_of_le` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.FrameSelectionWeightBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `a + (b - a) = b` in `ZT n`. -/
theorem zt_add_sub_left_cancel (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (a + (b - a)) b := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_sub]
  ring

/-- `a + (-b - a) = -b` in `ZT n`. -/
theorem zt_add_neg_sub_cancel (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (a + (-b - a)) (-b) := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg]
  ring

/-- `a - a = 0` in `ZT n`. -/
theorem zt_sub_self_zero (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (a - a) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `-(a - b) = b - a` in `ZT n`. -/
theorem zt_neg_sub_eq_sub_neg (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (-(a - b)) (b - a) := by
  apply ZT.derive
  rw [ZT.toZ_neg, ZT.toZ_sub, ZT.toZ_sub]
  ring

/-- `k ≤ r + monus k r`. -/
theorem le_add_monus_right (k r : PTm n) :
    Γ ⊢[PRAAx] le k (r + monus k r) :=
  Common.le_add_monus k r

/-- `a + (b - a) ≤ c → b ≤ c` in `ZT n`. -/
theorem zle_split_add_of_le (a b c : ZT n)
    (h : Γ ⊢[PRAAx] zle (a + (b - a)) c) :
    Γ ⊢[PRAAx] zle b c := by
  ipra_zle zsl h

#print axioms zt_add_sub_left_cancel
#print axioms zt_add_neg_sub_cancel
#print axioms zt_sub_self_zero
#print axioms zt_neg_sub_eq_sub_neg
#print axioms le_add_monus_right
#print axioms zle_split_add_of_le

end LeanProofs.IPRA.Foundations.FrameSelectionWeightBudgets
