import IPRADerivations.Foundations.ColumnHadamardCapBudgets

/-! # Reserve clock offsets, exception cutoffs, and product positivity

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting general reserve-sum positivity, clock monotonicity,
exception-range inclusion, triple-product positivity, and charge reserve bounds
at arbitrary arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positivity of the paired allowance reserve `1 + (V + W)`. -/
theorem reserve_sum_pos (V W : PTm n) :
    Γ ⊢[PRAAx] le one (one + (V + W)) :=
  le_add_right one (V + W)

/-- Adding any reserve offset `L` preserves the lower clock bound `t ≤ t + L`. -/
theorem reserve_clock_ge (t L : PTm n) :
    Γ ⊢[PRAAx] le t (t + L) :=
  le_add_right t L

/-- Any prime below the source cutoff `N` lies strictly below `N + succ D`. -/
theorem lt_add_succ_of_lt (p N D : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] lt p (N + succ D) :=
  le_trans h (le_add_right N (succ D))

/-- Any prime dividing a denominator bounded by `D` lies strictly below `N + succ D`. -/
theorem lt_add_succ_of_le (p N D : PTm n) (h : Γ ⊢[PRAAx] le p D) :
    Γ ⊢[PRAAx] lt p (N + succ D) :=
  le_trans (Order.succ_le_succ h) (le_add_left (succ D) N)

/-- Positivity of a right-associated triple product `A * (B * C)`. -/
theorem triple_pos (A B C : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (A * (B * C)) :=
  Common.one_le_mul _ _ hA (Common.one_le_mul _ _ hB hC)

/-- Nonnegativity witness for the embedded zero integer `ZT.ofNat zero`. -/
theorem nonneg_zero_zt :
    Γ ⊢[PRAAx] le (ZT.ofNat (zero : PTm n)).neg (ZT.ofNat (zero : PTm n)).pos :=
  le_refl zero

/-- Any sensitivity factor `S ≥ 1` ensures `E ≤ C + S * E`. -/
theorem charge_reserve_le (E S C : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le E (C + S * E) :=
  le_trans (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hS)) (le_add_left (S * E) C)

#print axioms reserve_sum_pos
#print axioms reserve_clock_ge
#print axioms lt_add_succ_of_lt
#print axioms lt_add_succ_of_le
#print axioms triple_pos
#print axioms nonneg_zero_zt
#print axioms charge_reserve_le

end LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds
