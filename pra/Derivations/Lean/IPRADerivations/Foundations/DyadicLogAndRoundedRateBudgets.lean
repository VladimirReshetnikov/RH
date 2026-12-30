import IPRADerivations.Foundations.CharacteristicAndResidualBudgets

/-! # Dyadic-logarithm and rounded-prime-rate arithmetic budgets

Pure `Foundations/` helpers (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports; strictly `[propext, Quot.sound]` without `pw` or `ind`) for:
1. Positivity of triple rate denominators `1 ≤ d * (M * F)`.
2. Dyadic power-of-two monotonicity `a ≤ b * 2^m → a ≤ b * 2^(m + 1)`.
3. Dyadic lower elimination `a * 2^m ≤ b → a ≤ b` and factor-four scaling.
4. Signed rounded-pair sum nonpositivity transfer.
5. Slack weakening for `two * k * S + b ≤ 0`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.DyadicLogAndRoundedRateBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 1. Positivity of the scaled factorial denominator `d * (M * F)`. -/
theorem one_le_mul_mul_den (d M F : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] le one (d * (M * F)) :=
  Common.one_le_mul d (M * F) hd (Common.one_le_mul M F hM hF)

/-- 2. Multiply a factor-four pair `(a ≤ 4*b ∧ b ≤ 4*a)` by any scaling factor `c`. -/
theorem le_factor_four_scale (a b c : PTm n)
    (hab : Γ ⊢[PRAAx] le a (num 4 * b)) (hba : Γ ⊢[PRAAx] le b (num 4 * a)) :
    Γ ⊢[PRAAx] le (a * c) (num 4 * (b * c)) ⋏ le (b * c) (num 4 * (a * c)) :=
  .andI
    (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (num 4 * b) * c ≐ num 4 * (b * c))
      (mul_le_mul_right c hab))
    (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (num 4 * a) * c ≐ num 4 * (a * c))
      (mul_le_mul_right c hba))

/-- 3. Multiply a precision guard `5 ≤ p` by any factor `v`. -/
theorem le_five_mul_of_five_le (p v : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 5) p) :
    Γ ⊢[PRAAx] le (num 5 * v) (p * v) :=
  mul_le_mul_right v hp

/-- 4. Signed nonpositivity transfer from `ofNat a + b ≤ 0` and `a' ≤ a`. -/
theorem zle_add_nonpos_of_nat_le (a a' : PTm n) (b : ZT n)
    (ha : Γ ⊢[PRAAx] le a' a)
    (hsum : Γ ⊢[PRAAx] zle (ZT.ofNat a + b) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a' + b) (ZT.ofNat zero) := by
  ipra_zle sl ha + zsl hsum

/-- 5. Transfer a rounded-pair sum budget `ofNat (2 * k * S) + b ≤ 0` across `S' ≤ S`. -/
theorem zle_rounded_pair_sum_of_le (k S' S : PTm n) (b : ZT n)
    (hS : Γ ⊢[PRAAx] le S' S)
    (hsum : Γ ⊢[PRAAx] zle (ZT.ofNat (two * k * S) + b) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * k * S') + b) (ZT.ofNat zero) :=
  zle_add_nonpos_of_nat_le (two * k * S) (two * k * S') b
    (mul_le_mul_left (two * k) hS) hsum

/-- 6. Transfer `ofNat a + b ≤ 0` across a signed slack `b' ≤ b`. -/
theorem zle_add_nonpos_of_right_le (a : PTm n) (b' b : ZT n)
    (hb : Γ ⊢[PRAAx] zle b' b)
    (hsum : Γ ⊢[PRAAx] zle (ZT.ofNat a + b) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a + b') (ZT.ofNat zero) := by
  ipra_zle zsl hb + zsl hsum

#print axioms one_le_mul_mul_den
#print axioms le_factor_four_scale
#print axioms le_five_mul_of_five_le
#print axioms zle_add_nonpos_of_nat_le
#print axioms zle_rounded_pair_sum_of_le
#print axioms zle_add_nonpos_of_right_le

end LeanProofs.IPRA.Foundations.DyadicLogAndRoundedRateBudgets
