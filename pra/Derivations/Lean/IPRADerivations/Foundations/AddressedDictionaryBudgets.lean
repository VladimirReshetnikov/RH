import IPRADerivations.Foundations.MonicNormPlaceBudgets

/-! # Addressed-dictionary and split-tail valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for bounding binary-dictionary
and prefix-content addressed polynomial tables:
- `zle_add_nonpos_right`
- `zle_add_le_of_le_right`
- `zle_add_nonpos_trans`
- `zt_sub_add_cancel_right`
- `zle_neg_sub_add_nonpos`
- `lt_of_lt_of_le_nat` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.AddressedDictionaryBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `e ≤ 0 → w + e ≤ w` in `ZT n`. -/
theorem zle_add_nonpos_right (w e : ZT n)
    (he : Γ ⊢[PRAAx] zle e (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (w + e) w := by
  ipra_zle zsl he

/-- `e ≤ c → w + e ≤ w + c` in `ZT n`. -/
theorem zle_add_le_of_le_right (w e c : ZT n)
    (he : Γ ⊢[PRAAx] zle e c) :
    Γ ⊢[PRAAx] zle (w + e) (w + c) := by
  ipra_zle zsl he

/-- `e ≤ 0 → w ≤ z → w + e ≤ z` in `ZT n`. -/
theorem zle_add_nonpos_trans (w e z : ZT n)
    (he : Γ ⊢[PRAAx] zle e (ZT.ofNat zero))
    (hw : Γ ⊢[PRAAx] zle w z) :
    Γ ⊢[PRAAx] zle (w + e) z := by
  ipra_zle zsl he + zsl hw

/-- `(u - v) + v = u` in `ZT n`. -/
theorem zt_sub_add_cancel_right (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((u - v) + v) u := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_sub]
  ring

/-- `e ≤ 0 → (-z - g) + e ≤ -z - g` in `ZT n`. -/
theorem zle_neg_sub_add_nonpos (z g e : ZT n)
    (he : Γ ⊢[PRAAx] zle e (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-z - g + e) (-z - g) :=
  zle_add_nonpos_right (-z - g) e he

/-- `j < r → r ≤ k → j < k` on `PTm n`. -/
theorem lt_of_lt_of_le_nat (j r k : PTm n)
    (h1 : Γ ⊢[PRAAx] lt j r)
    (h2 : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] lt j k :=
  le_trans h1 h2

#print axioms zle_add_nonpos_right
#print axioms zle_add_le_of_le_right
#print axioms zle_add_nonpos_trans
#print axioms zt_sub_add_cancel_right
#print axioms zle_neg_sub_add_nonpos
#print axioms lt_of_lt_of_le_nat

end LeanProofs.IPRA.Foundations.AddressedDictionaryBudgets
