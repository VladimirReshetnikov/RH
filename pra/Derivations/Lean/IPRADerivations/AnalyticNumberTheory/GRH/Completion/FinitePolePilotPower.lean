import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.BinomialThree
import IPRADerivations.AnalyticNumberTheory.Robin.Estimates.EtaSchedule
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential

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
open LeanProofs.IPRA.Analysis.ExponentialSeries (fact_succ' fact_zero')
open RationalValueBounds (positive_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selfLaw (x : PTm n) : Fm PTm n := le (pw x x) (fact x*pw (num 3) x)
ipra_subst selfLaw [fact]

private theorem self_zero : Γ ⊢[PRAAx] selfLaw (zero : PTm n) :=
  le_of_eq_add (d := zero)
    ((congrMul fact_zero' (pw_zero (num 3))).eqTrans
      ((show Γ ⊢[PRAAx] succ zero*one ≐ one+zero by ipra_ring).eqTrans
        (congrAdd (pw_zero (zero : PTm n)).eqSymm (.eqRefl _))))

private theorem self_step (x : PTm n) (ih : Γ ⊢[PRAAx] selfLaw x) : Γ ⊢[PRAAx] selfLaw (succ x) := by
  have bin := BinomialThree.binomial_three (Γ := Γ) x
  have first : Γ ⊢[PRAAx] le (pw (succ x) x*succ x) (num 3*pw x x*succ x) := mul_le_mul_right (succ x) bin
  have second : Γ ⊢[PRAAx] le (num 3*pw x x*succ x) (num 3*(fact x*pw (num 3) x)*succ x) :=
    mul_le_mul_right (succ x) (mul_le_mul_left (num 3) ih)
  have target : Γ ⊢[PRAAx] num 3*(fact x*pw (num 3) x)*succ x ≐ fact (succ x)*pw (num 3) (succ x) :=
    (show Γ ⊢[PRAAx] num 3*(fact x*pw (num 3) x)*succ x ≐ (fact x*succ x)*(pw (num 3) x*num 3) by ipra_ring).eqTrans
      (congrMul (fact_succ' x).eqSymm (pw_succ (num 3) x).eqSymm)
  exact le_congr (pw_succ (succ x) x).eqSymm target (le_trans first second)

/-- `x^x ≤ x! · 3^x`. -/
theorem self_power (x : PTm n) : Γ ⊢[PRAAx] le (pw x x) (fact x*pw (num 3) x) := by
  have all : Γ ⊢[PRAAx] .all (selfLaw (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_selfLaw]
    · exact self_zero
    · exact self_step (var 0) Prf.hyp0
  have at_x : Γ ⊢[PRAAx] selfLaw x := by
    simpa only [subst_selfLaw,Syn.subst_var,Syn.inst_zero] using all.allE x
  exact at_x

/-- `x^j ≤ j! · 3^x`: every Taylor term of the exponential at the integer `x` is at most `3^x`. -/
theorem power_factorial (x j : PTm n) : Γ ⊢[PRAAx] le (pw x j) (fact j*pw (num 3) x) := by
  have hx := GaussianRationalPolynomialExponential.factorial_positive (Γ := Γ) x
  refine .orE (le_total j x) ?_ ?_
  · let Δ := le j x :: Γ
    let d := monus x j
    have split : Δ ⊢[PRAAx] x ≐ j+d := eq_add_of_le Prf.hyp0
    have falling : Δ ⊢[PRAAx] le (fact x) (fact j*pw x d) :=
      le_congr (congrAp2 factF split.eqSymm (.eqRefl zero))
        (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl d) split.eqSymm)) (BinomialThree.fact_le_falling j d)
    have whole : Δ ⊢[PRAAx] pw x j*pw x d ≐ pw x x :=
      (pw_add x j d).eqSymm.eqTrans (congrAp2 powF split.eqSymm (.eqRefl x))
    have first : Δ ⊢[PRAAx] le (fact x*pw x j) (fact j*pw x x) :=
      le_congr (mul_comm _ _) ((show Δ ⊢[PRAAx] pw x j*(fact j*pw x d) ≐ fact j*(pw x j*pw x d) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) whole)) (mul_le_mul_left (pw x j) falling)
    have second : Δ ⊢[PRAAx] le (fact j*pw x x) (fact j*(fact x*pw (num 3) x)) :=
      mul_le_mul_left (fact j) (self_power x)
    exact positive_cancel hx.wk
      (le_congr (.eqRefl _) (by ipra_ring) (le_trans first second))
  · let Δ := le x j :: Γ
    let d := monus j x
    have split : Δ ⊢[PRAAx] j ≐ x+d := eq_add_of_le Prf.hyp0
    have rising : Δ ⊢[PRAAx] le (fact x*pw x d) (fact j) :=
      le_congr (.eqRefl _) (congrAp2 factF split.eqSymm (.eqRefl zero)) (EtaSchedule.fact_shift x d)
    have whole : Δ ⊢[PRAAx] pw x j ≐ pw x x*pw x d :=
      (congrAp2 powF split (.eqRefl x)).eqTrans (pw_add x x d)
    have first : Δ ⊢[PRAAx] le (pw x x*pw x d) (fact x*pw (num 3) x*pw x d) :=
      mul_le_mul_right (pw x d) (self_power x)
    have second : Δ ⊢[PRAAx] le (fact x*pw x d*pw (num 3) x) (fact j*pw (num 3) x) :=
      mul_le_mul_right (pw (num 3) x) rising
    exact le_congr whole.eqSymm (.eqRefl _)
      (le_trans (le_congr (.eqRefl _) (by ipra_ring) first) second)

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
