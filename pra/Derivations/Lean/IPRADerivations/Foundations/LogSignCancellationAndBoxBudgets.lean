import IPRADerivations.Foundations.NormalizedProductAndCyclicLogBudgets

/-! # Logarithm sign, common-term cancellation, shifted-floor, and box budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`, strictly
`[propext, Quot.sound]`) for signed-sum nonpositivity, common-term cancellation,
shifted-floor comparisons, box-rate sandwiches, and budget slack transitivity:
- `zle_sum_nonpos_of_le_neg`
- `zle_cancel_sum_nonpos`
- `zle_shifted_floor_sum_nonpos`
- `zle_box_single_sandwich`
- `zle_scaled_square_budget_slack`
- `zle_mul_le_of_budget_trans` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.LogSignCancellationAndBoxBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `a ≤ -b → a + b ≤ 0` in `ZT n`. -/
theorem zle_sum_nonpos_of_le_neg (a b : ZT n)
    (h : Γ ⊢[PRAAx] zle a (-b)) :
    Γ ⊢[PRAAx] zle (a + b) (ZT.ofNat zero) := by
  ipra_zle zsl h

/-- `X * T + r + s ≤ -b → (X * T + r + s) + b ≤ 0` in `ZT n`. -/
theorem zle_cancel_sum_nonpos (X T : PTm n) (r s b : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (X * T) + r + s) (-b)) :
    Γ ⊢[PRAAx] zle ((ZT.ofNat (X * T) + r + s) + b) (ZT.ofNat zero) := by
  ipra_zle zsl h

/-- `zf ≤ u - b → (zf - u) + b ≤ 0` in `ZT n`. -/
theorem zle_shifted_floor_sum_nonpos (u : PTm n) (zf b : ZT n)
    (h : Γ ⊢[PRAAx] zle zf (ZT.ofNat u - b)) :
    Γ ⊢[PRAAx] zle ((zf - ZT.ofNat u) + b) (ZT.ofNat zero) := by
  ipra_zle zsl h

/-- `b ≤ a + 1 → a + 1 ≤ c → b ≤ c` in `ZT n`. -/
theorem zle_box_single_sandwich (a b c : ZT n)
    (h1 : Γ ⊢[PRAAx] zle b (a + ZT.ofNat one))
    (h2 : Γ ⊢[PRAAx] zle (a + ZT.ofNat one) c) :
    Γ ⊢[PRAAx] zle b c := by
  ipra_zle zsl h1 + zsl h2

/-- Reassociate and weaken a scaled-square column allowance budget. -/
theorem zle_scaled_square_budget_slack (r : PTm n) (t a b c d : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat r * (t + (a + a) + b + ZT.ofNat (succ two))) c)
    (h2 : Γ ⊢[PRAAx] zle c d) :
    Γ ⊢[PRAAx] zle (ZT.ofNat r * ((t + (a + a)) + b + ZT.ofNat (succ two))) d := by
  ipra_zle zsl h1 + zsl h2

/-- `B * p ≤ w → w ≤ w' → B * p ≤ w'` in `ZT n`. -/
theorem zle_mul_le_of_budget_trans (B : PTm n) (p w w' : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat B * p) w)
    (h2 : Γ ⊢[PRAAx] zle w w') :
    Γ ⊢[PRAAx] zle (ZT.ofNat B * p) w' := by
  ipra_zle zsl h1 + zsl h2

#print axioms zle_sum_nonpos_of_le_neg
#print axioms zle_cancel_sum_nonpos
#print axioms zle_shifted_floor_sum_nonpos
#print axioms zle_box_single_sandwich
#print axioms zle_scaled_square_budget_slack
#print axioms zle_mul_le_of_budget_trans

end LeanProofs.IPRA.Foundations.LogSignCancellationAndBoxBudgets
