import IPRADerivations.Foundations.StackedRowBlockIndexing

/-! # Power-remainder payment budgets and quantitative lower-floor arithmetic

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting general payment, allowance-splitting, and floor-margin
bounds used by modular power-remainder cell tests and quantitative sample-floor
nonvanishing proofs at arbitrary arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.PowerRemainderAndFloorBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A strict remainder bound pays the quotient contribution whenever `1 ≤ V` and
`N * (U * Z) * Y ≤ L`. -/
theorem strict_remainder_paid (U V W Z N L Y X : PTm n)
    (hv : Γ ⊢[PRAAx] le one V)
    (room : Γ ⊢[PRAAx] le (N * (U * Z) * Y) L)
    (test : Γ ⊢[PRAAx] lt (W * Y) (X * Z)) :
    Γ ⊢[PRAAx] le ((N * U * Z + W * (L * V)) * Y) (X * ((L * V) * Z)) := by
  change Γ ⊢[PRAAx] le (succ (W * Y)) (X * Z) at test
  have paid := le_trans room (le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hv))
  ipra_le 𝔞 (L * V) * sl test + sl paid

/-- Split a summed allowance bound `N * C * (B^s + D^s) ≤ L` into both components. -/
theorem strict_allowance_split (N C B D s L : PTm n)
    (room : Γ ⊢[PRAAx] le (N * C * (pw B s + pw D s)) L) :
    Γ ⊢[PRAAx] le (N * C * pw B s) L ⋏ le (N * C * pw D s) L :=
  .andI (le_trans (mul_le_mul_left _ (le_add_right _ _)) room)
    (le_trans (mul_le_mul_left _ (le_add_left _ _)) room)

/-- Monotonicity of a split allowance bound under `c ≤ C`. -/
theorem strict_cost_room_mono (N c C B D s L : PTm n)
    (hc : Γ ⊢[PRAAx] le c C)
    (room : Γ ⊢[PRAAx] le (N * C * (pw B s + pw D s)) L) :
    Γ ⊢[PRAAx] le (N * c * pw B s) L ⋏ le (N * c * pw D s) L :=
  strict_allowance_split N c B D s L
    (le_trans (mul_le_mul_right (pw B s + pw D s) (mul_le_mul_left N hc)) room)

/-- A doubled floor margin `1 ≤ B` and `2 * B ≤ D` implies `1 ≤ D` and `B < D`. -/
theorem double_floor_lt_den (B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (two * B) D) :
    Γ ⊢[PRAAx] le one D ⋏ lt B D :=
  .andI (by ipra_le sl h + sl hB + 𝔞 B)
    (show Γ ⊢[PRAAx] le (succ B) D by ipra_le sl h + sl hB)

/-- Split a query-margin budget `K * B + 2 * B^m ≤ U` into both summands. -/
theorem query_margin_split (K B m U : PTm n)
    (h : Γ ⊢[PRAAx] le (K * B + two * pw B m) U) :
    Γ ⊢[PRAAx] le (K * B) U ⋏ le (two * pw B m) U :=
  .andI (le_trans (le_add_right _ _) h) (le_trans (le_add_left _ _) h)

/-- Positivity of the product floor denominator `B^m`. -/
theorem floor_product_den_pos (B m : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (pw B m) :=
  pw_one_le hB m

/-- Monotonicity `1 * B ≤ (1 + 1) * B`. -/
theorem floor_mul_two_le (B : PTm n) :
    Γ ⊢[PRAAx] le (one * B) ((one + one) * B) :=
  mul_le_mul_right B (le_add_right one one)

#print axioms strict_remainder_paid
#print axioms strict_allowance_split
#print axioms strict_cost_room_mono
#print axioms double_floor_lt_den
#print axioms query_margin_split
#print axioms floor_product_den_pos
#print axioms floor_mul_two_le

end LeanProofs.IPRA.Foundations.PowerRemainderAndFloorBudgets
