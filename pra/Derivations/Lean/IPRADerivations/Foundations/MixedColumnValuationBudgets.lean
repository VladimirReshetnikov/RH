import IPRADerivations.Foundations.PrescribedProductBudgets

/-! # Mixed right-changed column valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for negated signed
exponents, doubled polynomial degrees, and rank-shifted valuation bounds:
- `zle_neg_self_add`, `zt_neg_neg_eq`, `zle_neg_le_neg`
- `zt_eq_zero_of_neg_eq_zero`, `le_add_double_of_le`, `zle_rank_shift_mono` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.MixedColumnValuationBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `u + (-u) ≤ 0` in `ZT n`. -/
theorem zle_neg_self_add (u : ZT n) :
    Γ ⊢[PRAAx] zle (u + (-u)) (ZT.ofNat zero) := by
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat zero) := le_refl _
  ipra_zle zsl hz

/-- Double negation `-(-u) = u` in `ZT n`. -/
theorem zt_neg_neg_eq (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (-(-u)) u := by
  apply ZT.derive
  rw [ZT.toZ_neg, ZT.toZ_neg, neg_neg]

/-- Negation reverses signed inequalities in `ZT n`. -/
theorem zle_neg_le_neg (u v : ZT n)
    (h : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] zle (-v) (-u) := by
  ipra_zle zsl h

/-- If `-u = 0` in `ZT n`, then `u = 0`. -/
theorem zt_eq_zero_of_neg_eq_zero (u : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (-u) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat zero) := by
  apply ZT.derive
  have h1 := ZT.toZ_eq h
  rw [ZT.toZ_neg, ZT.toZ_ofNat] at h1
  rw [ZT.toZ_ofNat]
  exact neg_eq_zero.mp h1

/-- Doubling preserves natural-number inequalities: `d ≤ d' → d + d ≤ d' + d'`. -/
theorem le_add_double_of_le (d d' : PTm n)
    (h : Γ ⊢[PRAAx] le d d') :
    Γ ⊢[PRAAx] le (d + d) (d' + d') := by
  ipra_le sl h + sl h

/-- Monotonicity of the rank-scaled shift inequality `S * (r + r) * u ≤ e`. -/
theorem zle_rank_shift_mono (S r : PTm n) (u v e : ZT n)
    (huv : Γ ⊢[PRAAx] zle u v)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * v) e) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * u) e := by
  ipra_zle 𝔞 (S * (r + r)) * zsl huv + zsl hv

#print axioms zle_neg_self_add
#print axioms zt_neg_neg_eq
#print axioms zle_neg_le_neg
#print axioms zt_eq_zero_of_neg_eq_zero
#print axioms le_add_double_of_le
#print axioms zle_rank_shift_mono

end LeanProofs.IPRA.Foundations.MixedColumnValuationBudgets
