import IPRADerivations.Foundations.WeightedShiftAndConstantBudgets

/-! # Short-column shift monotonicity and zero-exponent budgets

Pure `Foundations/` helpers at arbitrary arity `n` supporting `minValScan`
valuation-floor checks and unit-scalar constant factors:
- `zle_neg_zero_left`, `zle_of_eq_zero_left`, `zle_mul_zero_eq_zero`
- `zle_shift_mono`, `zle_one_mul_eq`, `zle_trans_zero` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ShortColumnShiftBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- From `0 ≤ v`, deduce `-v ≤ 0`. -/
theorem zle_neg_zero_left (v : ZT n) (h : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (-v) (ZT.ofNat zero) := by
  ipra_zle zsl h

/-- If `v = 0` and `0 ≤ e`, then `-(S * v) ≤ e`. -/
theorem zle_of_eq_zero_left (S : PTm n) (v e : ZT n)
    (hv : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat zero))
    (he : Γ ⊢[PRAAx] zle (ZT.ofNat zero) e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) e := by
  ipra_zle zsl he with 𝔞 S * ZT.toZ_eq hv

/-- If `v = 0`, then `-(S * v) ≤ 0`. -/
theorem zle_mul_zero_eq_zero (S : PTm n) (v : ZT n)
    (hv : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) (ZT.ofNat zero) :=
  zle_of_eq_zero_left S v (ZT.ofNat zero) hv (le_refl _)

/-- Monotonicity of the weighted short-column shift price in `u`. -/
theorem zle_shift_mono (S r : PTm n) (u u' e : ZT n)
    (hu : Γ ⊢[PRAAx] zle u u')
    (he : Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * u') e) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * u) e := by
  ipra_zle 𝔞 (S * (r + r)) * zsl hu + zsl he

/-- `1 * u = u` in `ZT n`. -/
theorem zle_one_mul_eq (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * u) u := by
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat]
  change Groth.ι (Q.mk Γ (succ zero)) * ZT.toZ Γ u = ZT.toZ Γ u
  rw [show Q.mk Γ (succ zero) = 1 from rfl, map_one, _root_.one_mul]

/-- Transitivity through `ZT.ofNat zero`. -/
theorem zle_trans_zero (u e : ZT n)
    (h1 : Γ ⊢[PRAAx] zle u (ZT.ofNat zero))
    (h2 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) e) :
    Γ ⊢[PRAAx] zle u e := by
  ipra_zle zsl h1 + zsl h2

#print axioms zle_neg_zero_left
#print axioms zle_of_eq_zero_left
#print axioms zle_mul_zero_eq_zero
#print axioms zle_shift_mono
#print axioms zle_one_mul_eq
#print axioms zle_trans_zero

end LeanProofs.IPRA.Foundations.ShortColumnShiftBudgets
