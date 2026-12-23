import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-! # A dyadic lower bound for factorials

The first `m` factors cover `m` and the next `K` factors each
contribute at least two. The prefix divides the whole factorial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FactorialGrowth

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos factorial_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fact_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (fact a) (fact b) :=
  dvd_le_of_pos (dvd_prod_prefix (succ (var 0)) zero h) (fact_pos b)

/-- `m · 2^K ≤ H!` for `1 ≤ m` and `m + K ≤ H`. -/
theorem mul_pow_le_fact {m K H : PTm n} (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] le (m+K) H) :
    Γ ⊢[PRAAx] le (m*pw two K) (fact H) := by
  have pos := Common.pos_of_one_le hm
  have low : Γ ⊢[PRAAx] le m (fact m) := dvd_le_of_pos
    (dvd_congr_left pos.eqSymm (dvd_fact (le_congr pos (.eqRefl m) (le_refl m)))) (fact_pos m)
  exact le_trans (Common.mul_le_mul low (pw_le_pw K (Order.succ_le_succ hm)))
    (le_trans (factorial_interval m K).andE₁ (fact_mono h))

#print axioms fact_mono
#print axioms mul_pow_le_fact

end LeanProofs.IPRA.Combinatorics.FactorialGrowth
