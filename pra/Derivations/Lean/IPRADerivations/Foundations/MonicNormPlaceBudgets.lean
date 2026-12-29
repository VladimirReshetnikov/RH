import IPRADerivations.Foundations.ProductRatioAndMonicScalarBudgets
import IPRADerivations.Foundations.ScaledChangeAndSplitAuxBudgets

/-! # Monic-norm finite-place valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for transporting signed
monic-norm valuation bounds across valuation equalities and residue-degree
multiplications:
- `zle_neg_mul_of_eq_and_le`
- `zle_neg_mul_of_eq_and_nonpos`
- `zt_mul_nat_zero_left_eq`
- `zle_mul_nat_zero_left`
- `zle_of_mul_nat_le_and_le`
- `zle_scale_right_ofNat` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.MonicNormPlaceBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `v = w → -(S_sc * w) ≤ B → -(S_sc * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_and_le (S_sc : PTm n) (v w B : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq v w)
    (hle : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * w)) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) B := by
  have heq' : ZT.toZ Γ (-(ZT.ofNat S_sc * w)) = ZT.toZ Γ (-(ZT.ofNat S_sc * v)) := by
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq heq]
  exact IntOrder.zle_congr heq' rfl hle

/-- `v = w → -(S_sc * w) ≤ 0 → -(S_sc * v) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_of_eq_and_nonpos (S_sc : PTm n) (v w : ZT n)
    (heq : Γ ⊢[PRAAx] ZT.eq v w)
    (hle : Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * w)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S_sc * v)) (ZT.ofNat zero) :=
  zle_neg_mul_of_eq_and_le S_sc v w (ZT.ofNat zero) heq hle

/-- `0 * m = 0` in `ZT n`. -/
theorem zt_mul_nat_zero_left_eq (m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero * ZT.ofNat m) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  ring

/-- `0 * m ≤ 0` in `ZT n`. -/
theorem zle_mul_nat_zero_left (m : PTm n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero * ZT.ofNat m) (ZT.ofNat zero) := by
  exact IntOrder.zle_congr (ZT.toZ_eq (zt_mul_nat_zero_left_eq m)).symm rfl (le_refl _)

/-- `a ≤ B * m → B * m ≤ C → a ≤ C` in `ZT n`. -/
theorem zle_of_mul_nat_le_and_le (m : PTm n) (a B C : ZT n)
    (h1 : Γ ⊢[PRAAx] zle a (B * ZT.ofNat m))
    (h2 : Γ ⊢[PRAAx] zle (B * ZT.ofNat m) C) :
    Γ ⊢[PRAAx] zle a C := by
  ipra_zle zsl h1 + zsl h2

/-- `a ≤ b → a * m ≤ b * m` in `ZT n`. -/
theorem zle_scale_right_ofNat (m : PTm n) (a b : ZT n)
    (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (a * ZT.ofNat m) (b * ZT.ofNat m) := by
  ipra_zle 𝔞 m * zsl h

#print axioms zle_neg_mul_of_eq_and_le
#print axioms zle_neg_mul_of_eq_and_nonpos
#print axioms zt_mul_nat_zero_left_eq
#print axioms zle_mul_nat_zero_left
#print axioms zle_of_mul_nat_le_and_le
#print axioms zle_scale_right_ofNat

end LeanProofs.IPRA.Foundations.MonicNormPlaceBudgets
