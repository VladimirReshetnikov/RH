import IPRADerivations.Foundations.PowerRemainderAndFloorBudgets

/-! # Column Hadamard cap positivity, cleared-denominator bounds, and monotonicity

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting general squared-denominator positivity, cleared-ratio
Hadamard price identities, and paired strict-allowance splitting bounds at
arbitrary arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ColumnHadamardCapBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positivity of the squared denominator `B * B`. -/
theorem sq_pos (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (B * B) :=
  Common.one_le_mul _ _ hB hB

/-- Positivity of the squared-tolerance product denominator `B * B * 1`. -/
theorem sq_mul_one_pos (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (B * B * one) :=
  Common.one_le_mul _ _ (sq_pos B hB) (le_refl one)

/-- Positivity of the powered squared-tolerance denominator `(B * B * 1)^r`. -/
theorem sq_pow_pos (B r : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (pw (B * B * one) r) :=
  pw_one_le (sq_mul_one_pos B hB) r

/-- Reassociate a cleared column-cap inequality into rational-product representation order. -/
theorem column_cap_cleared_le (h A B M_num M_den : PTm n)
    (hc : Γ ⊢[PRAAx] le (h * (A * A) * M_den) (M_num * (B * B))) :
    Γ ⊢[PRAAx] le ((A * A * h) * M_den) (M_num * (B * B * one)) :=
  le_congr (by ipra_ring) (by ipra_ring) hc

/-- Reassociate a cleared `r`-th power Hadamard cap inequality into rational-product representation order. -/
theorem hadamard_power_cleared_le (h A B r S_num S_den : PTm n)
    (hc : Γ ⊢[PRAAx] le (pw (h * (A * A)) r * S_den) (S_num * pw (B * B) r)) :
    Γ ⊢[PRAAx] le (pw (A * A * h) r * S_den) (S_num * pw (B * B * one) r) := by
  have hl : Γ ⊢[PRAAx] pw (h * (A * A)) r ≐ pw (A * A * h) r := by
    ipra_congr (pw (var 0) (var 1) : PTm 2) with [by ipra_ring, .eqRefl r]
  have hr : Γ ⊢[PRAAx] pw (B * B) r ≐ pw (B * B * one) r := by
    ipra_congr (pw (var 0) (var 1) : PTm 2) with [by ipra_ring, .eqRefl r]
  exact le_congr (congrMul hl (.eqRefl _)) (congrMul (.eqRefl _) hr) hc

/-- The combined denominator `1 + (V + W)` satisfies `1 ≤`, `V ≤`, and `W ≤`. -/
theorem strict_allowance_pair_rooms (V W : PTm n) :
    Γ ⊢[PRAAx] le one (one + (V + W)) ⋏ le V (one + (V + W)) ⋏ le W (one + (V + W)) :=
  .andI (le_add_right _ _)
    (.andI (le_trans (le_add_right _ _) (le_add_left _ _))
      (le_trans (le_add_left _ _) (le_add_left _ _)))

/-- Monotonicity of cleared column-cap fractions `h * A^2 / B^2 ≤ h * A'^2 / B'^2`. -/
theorem column_cap_mono (h A A' B B' : PTm n)
    (hA : Γ ⊢[PRAAx] le A A') (hB : Γ ⊢[PRAAx] le B' B) :
    Γ ⊢[PRAAx] le (h * (A * A) * (B' * B')) (h * (A' * A') * (B * B)) := by
  have hsqA : Γ ⊢[PRAAx] le (A * A) (A' * A') :=
    le_trans (mul_le_mul_right A hA) (mul_le_mul_left A' hA)
  have hsqB : Γ ⊢[PRAAx] le (B' * B') (B * B) :=
    le_trans (mul_le_mul_right B' hB) (mul_le_mul_left B hB)
  exact le_trans (mul_le_mul_right (B' * B') (mul_le_mul_left h hsqA))
    (mul_le_mul_left (h * (A' * A')) hsqB)

#print axioms sq_pos
#print axioms sq_mul_one_pos
#print axioms sq_pow_pos
#print axioms column_cap_cleared_le
#print axioms hadamard_power_cleared_le
#print axioms strict_allowance_pair_rooms
#print axioms column_cap_mono

end LeanProofs.IPRA.Foundations.ColumnHadamardCapBudgets
