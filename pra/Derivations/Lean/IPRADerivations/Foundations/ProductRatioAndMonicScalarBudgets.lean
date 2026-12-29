import IPRADerivations.Foundations.ScaledChangeAndSplitAuxBudgets

/-! # Product-ratio and monic-extension scalar valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for bounding signed
product-ratio and monic-extension inverse-certificate valuations:
- `zle_neg_mul_nonpos_of_zero_le`, `zle_trans_three`, `zle_scale_le_of_le`
- `zt_neg_mul_scale_assoc`, `zle_one_mul_cancel_left`, `one_le_mul_three` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ProductRatioAndMonicScalarBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `0 ≤ v → -(S_sc * v) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_nonpos_of_zero_le (S_sc : PTm n) (v : ZT n)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat zero) := by
  ipra_zle 𝔞 S_sc * zsl hv

/-- Three-step transitivity `a ≤ b → b ≤ c → c ≤ d → a ≤ d` in `ZT n`. -/
theorem zle_trans_three (a b c d : ZT n)
    (h1 : Γ ⊢[PRAAx] zle a b)
    (h2 : Γ ⊢[PRAAx] zle b c)
    (h3 : Γ ⊢[PRAAx] zle c d) :
    Γ ⊢[PRAAx] zle a d := by
  ipra_zle zsl h1 + zsl h2 + zsl h3

/-- `a ≤ b → e * a ≤ e * b` in `ZT n`. -/
theorem zle_scale_le_of_le (e : PTm n) (a b : ZT n)
    (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat e * a) (ZT.ofNat e * b) := by
  ipra_zle 𝔞 e * zsl h

/-- `-((h_deg * P_sc) * v) = c → -(h_deg * (P_sc * v)) = c` in `ZT n`. -/
theorem zt_neg_mul_scale_assoc (h_deg P_sc : PTm n) (v c : ZT n)
    (h1 : Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h_deg * P_sc) * v)) c) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat h_deg * (ZT.ofNat P_sc * v))) c := by
  apply ZT.derive
  rw [← ZT.toZ_eq h1, ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
    ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

/-- `1 * a ≤ b → a ≤ b` in `ZT n`. -/
theorem zle_one_mul_cancel_left (a b : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat one * a) b) :
    Γ ⊢[PRAAx] zle a b := by
  ipra_zle zsl h

/-- `1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ a * b * c`. -/
theorem one_le_mul_three (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le one (a * b * c) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ ha hb) hc

#print axioms zle_neg_mul_nonpos_of_zero_le
#print axioms zle_trans_three
#print axioms zle_scale_le_of_le
#print axioms zt_neg_mul_scale_assoc
#print axioms zle_one_mul_cancel_left
#print axioms one_le_mul_three

end LeanProofs.IPRA.Foundations.ProductRatioAndMonicScalarBudgets
