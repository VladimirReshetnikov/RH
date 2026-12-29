import IPRADerivations.Foundations.CompressedDegreeBudgets

/-! # Prefix-shift and frame-slice valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for splitting signed
valuation shifts across diagonal-prefix scaling and weakening degree bounds:
- `zt_sub_add_cancel`, `zt_add_sub_cancel`, `zle_sub_of_le_add`
- `zle_add_of_sub_le`, `zle_rank_shift_split`, `le_succ_of_le` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.PrefixShiftAndFrameBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(u - v) + v = u` in `ZT n`. -/
theorem zt_sub_add_cancel (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((u - v) + v) u := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_sub]
  ring

/-- `(u + v) - v = u` in `ZT n`. -/
theorem zt_add_sub_cancel (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((u + v) - v) u := by
  apply ZT.derive
  rw [ZT.toZ_sub, ZT.toZ_add]
  ring

/-- `u ≤ w + v → u - v ≤ w` in `ZT n`. -/
theorem zle_sub_of_le_add (u v w : ZT n)
    (h : Γ ⊢[PRAAx] zle u (w + v)) :
    Γ ⊢[PRAAx] zle (u - v) w := by
  ipra_zle zsl h

/-- `u - v ≤ w → u ≤ w + v` in `ZT n`. -/
theorem zle_add_of_sub_le (u v w : ZT n)
    (h : Γ ⊢[PRAAx] zle (u - v) w) :
    Γ ⊢[PRAAx] zle u (w + v) := by
  ipra_zle zsl h

/-- Combine a split rank-scaled shift `S * (r + r) * (u - v) + S * (r + r) * v ≤ e`. -/
theorem zle_rank_shift_split (S r : PTm n) (u v e : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * (u - v) + ZT.ofNat (S * (r + r)) * v) e) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * u) e := by
  ipra_zle zsl h

/-- `a ≤ b → a ≤ succ b`. -/
theorem le_succ_of_le (a b : PTm n)
    (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le a (succ b) :=
  le_trans h (le_succ_self b)

#print axioms zt_sub_add_cancel
#print axioms zt_add_sub_cancel
#print axioms zle_sub_of_le_add
#print axioms zle_add_of_sub_le
#print axioms zle_rank_shift_split
#print axioms le_succ_of_le

end LeanProofs.IPRA.Foundations.PrefixShiftAndFrameBudgets
