import IPRADerivations.Analysis.Exponential.FiniteSeries.ScalarSeries.FactorialPowerBound

/-!
# The exponential majorant of a Taylor term at an integer node

For natural numbers `x` and `j` the Taylor term `x^j / j!` of the exponential at `x` is at most
`3^x`. In cleared form: `x^j ≤ j! · 3^x`.

* `self_power`: `x^x ≤ x! · 3^x`, by induction on `x` from `(x + 1)^x ≤ 3 x^x`;
* `power_factorial`: `x^j ≤ j! · 3^x` for all `x` and `j`, by comparing `j` with `x`;
* `node_term`: `i^j · (2^(3j+1) · 2^i) ≤ 2^(17i+1) · j!`, the form in which the bound pays one entry
  of a finite Laplace moment whose weight at the node `i` is `2^-(17i+1)`.

All statements are object derivations with free object variables.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotPower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.FactorialPowerBound (self_power power_factorial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cleared payment of one moment entry: `i^j · (2^(3j+1) · 2^i) ≤ 2^(17i+1) · j!`. -/
theorem node_term (i j : PTm n) :
    Γ ⊢[PRAAx] le (pw i j*(pw two (num 3*j+one)*pw two i)) (pw two (num 17*i+one)*fact j) := by
  have three : Γ ⊢[PRAAx] le (num 3 : PTm n) (num 4) := le_of_eq_add (d := one) (by ipra_ring)
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  have eight : Γ ⊢[PRAAx] pw two (num 3) ≐ num 8 :=
    (pw_succ two two).eqTrans ((congrMul four (.eqRefl two)).eqTrans (by ipra_ring))
  have base : Γ ⊢[PRAAx] le (pw (num 8*i) j) (fact j*pw (num 4) (num 8*i)) :=
    le_trans (power_factorial (num 8*i) j) (mul_le_mul_left (fact j) (pw_le_pw (num 8*i) three))
  have left : Γ ⊢[PRAAx] pw (num 8*i) j ≐ pw two (num 3*j)*pw i j :=
    (pw_mul_bases (num 8) i j).eqTrans
      (congrMul ((congrAp2 powF (.eqRefl j) eight.eqSymm).eqTrans (pw_pow two (num 3) j)) (.eqRefl _))
  have right : Γ ⊢[PRAAx] pw (num 4) (num 8*i) ≐ pw two (num 16*i) :=
    (congrAp2 powF (.eqRefl _) four.eqSymm).eqTrans
      ((pw_pow two two (num 8*i)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
  have core : Γ ⊢[PRAAx] le (pw two (num 3*j)*pw i j) (fact j*pw two (num 16*i)) :=
    le_congr left (congrMul (.eqRefl _) right) base
  have scaled := mul_le_mul_right (two*pw two i) core
  have lhs : Γ ⊢[PRAAx] pw two (num 3*j)*pw i j*(two*pw two i) ≐ pw i j*(pw two (num 3*j+one)*pw two i) :=
    (show Γ ⊢[PRAAx] pw two (num 3*j)*pw i j*(two*pw two i) ≐ pw i j*(pw two (num 3*j)*two*pw two i) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (congrMul ((congrMul (.eqRefl _) (pw_one two).eqSymm).eqTrans
        (pw_add two (num 3*j) one).eqSymm) (.eqRefl _)))
  have rhs : Γ ⊢[PRAAx] fact j*pw two (num 16*i)*(two*pw two i) ≐ pw two (num 17*i+one)*fact j :=
    (show Γ ⊢[PRAAx] fact j*pw two (num 16*i)*(two*pw two i) ≐ pw two (num 16*i)*pw two i*two*fact j by ipra_ring).eqTrans
      (congrMul ((congrMul (pw_add two (num 16*i) i).eqSymm (pw_one two).eqSymm).eqTrans
        ((pw_add two (num 16*i+i) one).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))) (.eqRefl _))
  exact le_congr lhs rhs scaled

#print axioms power_factorial
#print axioms node_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotPower
