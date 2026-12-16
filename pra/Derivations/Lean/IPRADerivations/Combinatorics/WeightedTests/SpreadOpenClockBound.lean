import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda
import IPRADerivations.Foundations.PowerTactics

/-! # Clock and predecessor factorial in the open-cell estimate

The k rank factors use the fourth-power bound. Allow a factor of two for rounding the place constant. Each additional
factor needs only one power of the base before taking fourth powers. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (fact_le_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {k b R p q P Q : PTm n}

theorem open_clock_bound (ρ : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hp : Γ ⊢[PRAAx] le p (num 4*q)) (hP : Γ ⊢[PRAAx] le P (R*Q))
    (hb : Γ ⊢[PRAAx] le (pw (num 8*k*R) (num 4)) b) :
    Γ ⊢[PRAAx] le (pw (pw two (succ ρ) * pw p (two*ρ+one) * pw P (k+(two*ρ+one)) * fact (pred k)) (num 4))
      (pw b k * pw (pw q (two*ρ+one) * pw Q (k+(two*ρ+one)) * pw b (two*ρ+one)) (num 4)) := by
  let u := two*ρ+one
  have hpred : Γ ⊢[PRAAx] le (pred k) k := by ipra_le! with [Common.pos_of_one_le hk]
  have factorial := le_trans (fact_le_pow (pred k))
    (le_trans (pw_le_pw (pred k) hpred) (pw_le_pw_exp hk hpred))
  have terms := Common.mul_le_mul (Common.mul_le_mul
    (Common.mul_le_mul (pw_le_pw_exp Common.one_le_two
      (show Γ ⊢[PRAAx] le (succ ρ) u by unfold u; ipra_le!)) (pw_le_pw u hp))
    (pw_le_pw (k+u) hP)) factorial
  have tail : Γ ⊢[PRAAx] le (num 8*R) b := by
    refine le_trans ?_ (le_trans (le_base_pw (by ipra_le!)) hb)
    exact mul_le_mul_right R (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hk))
  have main := le_trans (pw_le_pw (num 4) (show Γ ⊢[PRAAx] le (k*R) (num 8*k*R) by
    ipra_le!)) hb
  refine le_trans (pw_le_pw (num 4) terms) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (Common.mul_le_mul (pw_le_pw k main)
    (pw_le_pw (num 4) (mul_le_mul_left (pw q u*pw Q (k+u)) (pw_le_pw u tail))))

#print axioms open_clock_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
