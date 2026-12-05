import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums

/-!
# A finite integration estimate for monomials

The exact sum of (i^k) over (i<N) sandwiches the endpoint (N^{k+1})
after multiplying by (k+1). The difference is nonnegative and is at
most ((k+1)N^k). This supplies a denominator-cleared left-grid error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ArctanMonomialGrid

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (moment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerBody : PTm 2 := pw (var 0) (var 1)

def powerSum (k N : PTm n) : PTm n := ap2 (sumF powerBody) N k
ipra_subst powerSum

@[simp] theorem power_body_at (k i : PTm n) : inst2 powerBody i k = pw i k := by
  simp only [inst2, powerBody, pw, subst_ap2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem power_sum_succ (k N : PTm n) :
    Γ ⊢[PRAAx] powerSum k (succ N) ≐ powerSum k N + pw N k := by
  simpa only [powerSum, power_body_at] using sum_succ' (Γ := Γ) powerBody N k

/-- The exact natural fold of the left-hand monomial samples. -/
theorem power_sum_sandwich (k N : PTm n) :
    Γ ⊢[PRAAx] le (succ k * powerSum k N) (pw N (succ k)) ⋏
      le (pw N (succ k)) (succ k * (powerSum k N + pw N k)) :=
  have h := moment (Γ := Γ) k N
  .andI h.andE₁ (le_congr (.eqRefl _) (mul_add (succ k) (powerSum k N) (pw N k)).eqSymm h.andE₂)

def deficit (k N : PTm n) : PTm n := monus (pw N (succ k)) (succ k * powerSum k N)
ipra_subst deficit [pw]

theorem deficit_eq (k N : PTm n) :
    Γ ⊢[PRAAx] pw N (succ k) ≐ succ k * powerSum k N + deficit k N :=
  eq_add_of_le (power_sum_sandwich k N).andE₁

theorem deficit_bound (k N : PTm n) :
    Γ ⊢[PRAAx] le (deficit k N) (succ k * pw N k) :=
  le_of_add_le_add_right
    (le_congr ((deficit_eq k N).eqTrans (add_comm _ _)) (add_comm _ _) (moment k N).andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ArctanMonomialGrid
