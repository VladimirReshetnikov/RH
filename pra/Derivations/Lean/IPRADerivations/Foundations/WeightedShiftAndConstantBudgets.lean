import IPRADerivations.Foundations.FactorizedValuationBudgets
import IPRADerivations.Foundations.ReserveClockAndExceptionBounds

/-! # Weighted shift and constant-factor valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for per-column shift
allowances and constant-factor valuation scaling:
- `lt_of_add_succ_le`, `le_of_add_succ_le`
- `zle_neg_mul_nonpos`, `zle_scale_neg_mul`, `zle_scale_neg_mul_zero`
- `zle_shift_mul_zero` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.WeightedShiftAndConstantBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- From `b + succ a ≤ c`, deduce `a < c`. -/
theorem lt_of_add_succ_le (a b c : PTm n)
    (h : Γ ⊢[PRAAx] le (b + succ a) c) :
    Γ ⊢[PRAAx] lt a c :=
  le_trans (le_add_left (succ a) b) h

/-- From `a + succ b ≤ c`, deduce `a ≤ c`. -/
theorem le_of_add_succ_le (a b c : PTm n)
    (h : Γ ⊢[PRAAx] le (a + succ b) c) :
    Γ ⊢[PRAAx] le a c :=
  le_trans (le_add_right a (succ b)) h

/-- If `0 ≤ v`, then `-(S * v) ≤ 0`. -/
theorem zle_neg_mul_nonpos (S : PTm n) (v : ZT n)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) (ZT.ofNat zero) := by
  ipra_zle 𝔞 S * zsl hv

/-- Scale `-(S * v) ≤ e` by a natural multiplier `m`. -/
theorem zle_scale_neg_mul (m S : PTm n) (v e : ZT n)
    (h : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (ZT.ofNat m * v))) (ZT.ofNat m * e) := by
  ipra_zle 𝔞 m * zsl h

/-- Scale `-(S * v) ≤ 0` by a natural multiplier `m`. -/
theorem zle_scale_neg_mul_zero (m S : PTm n) (v : ZT n)
    (h : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (ZT.ofNat m * v))) (ZT.ofNat m * ZT.ofNat zero) :=
  zle_scale_neg_mul m S v (ZT.ofNat zero) h

/-- A zero column shift has nonpositive weighted cost. -/
theorem zle_shift_mul_zero (S r : PTm n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * ZT.ofNat zero) (ZT.ofNat zero) := by
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat zero) := le_refl _
  ipra_zle zsl hz

#print axioms lt_of_add_succ_le
#print axioms le_of_add_succ_le
#print axioms zle_neg_mul_nonpos
#print axioms zle_scale_neg_mul
#print axioms zle_scale_neg_mul_zero
#print axioms zle_shift_mul_zero

end LeanProofs.IPRA.Foundations.WeightedShiftAndConstantBudgets
