import IPRADerivations.Combinatorics.MultiIndexFactorial
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.RewriteTactics

/-! The exact multinomial quotient of a coded exponent vector. A
prefix step multiplies by a binomial coefficient. This also covers
empty vectors and zero exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' binom_self')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open MultiIndexFactorial (multiFact subst_multiFact multiFact_succ)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multinomial (A N : PTm n) := quo (fact (totalDegree A N)) (multiFact A N)
ipra_subst multinomial [totalDegree,fact]

def exactFactorial (A N : PTm n) :=
  le one (multiFact A N) ⋏ fact (totalDegree A N) ≐ multiFact A N * multinomial A N
ipra_subst exactFactorial [totalDegree,fact]

theorem degree_zero (A : PTm n) : Γ ⊢[PRAAx] totalDegree A zero ≐ zero := sum_zero _ _

theorem degree_succ (A i : PTm n) :
    Γ ⊢[PRAAx] totalDegree A (succ i) ≐ totalDegree A i + entry A i := by
  simpa only [totalDegree,degree_body_at] using sum_succ' (Γ := Γ) degreeBody i A

theorem coordinate_bound (A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (entry A i) (totalDegree A N) := by
  have e := term_le_sum degreeBody (x := A) hi
  rw [degree_body_at] at e
  exact e

theorem multinomial_zero (A : PTm n) : Γ ⊢[PRAAx] multinomial A zero ≐ one := by
  have e : Γ ⊢[PRAAx] multiFact A zero ≐ one := prod_zero _ _
  have f : Γ ⊢[PRAAx] fact (totalDegree A zero) ≐ one :=
    (congrAp2 factF (degree_zero _) (.eqRefl _)).eqTrans (fact_zero _)
  exact Division.quo_eq_mul (Common.pos_of_one_le (le_congr (.eqRefl _) e.eqSymm (le_refl _)))
    (f.eqTrans ((congrMul e (.eqRefl _)).eqTrans (one_mul _)).eqSymm)

private theorem initial (A : PTm n) : Γ ⊢[PRAAx] exactFactorial A zero := by
  have e : Γ ⊢[PRAAx] multiFact A zero ≐ one := prod_zero _ _
  have f : Γ ⊢[PRAAx] fact (totalDegree A zero) ≐ one :=
    (congrAp2 factF (degree_zero _) (.eqRefl _)).eqTrans (fact_zero _)
  exact .andI (le_congr (.eqRefl _) e.eqSymm (le_refl _))
    (f.eqTrans ((congrMul e (multinomial_zero _)).eqTrans (one_mul _)).eqSymm)

theorem split_factorial (a b : PTm n) :
    Γ ⊢[PRAAx] fact (a+b) ≐ (fact a * fact b)*binom (a+b) a :=
  (binom_eq (le_add_right a b)).eqTrans
    (congrMul (congrMul (.eqRefl _) (congrAp2 factF (add_monus' b a) (.eqRefl _))) (.eqRefl _))

private theorem advance (A i : PTm n) (ih : Γ ⊢[PRAAx] exactFactorial A i) :
    Γ ⊢[PRAAx] exactFactorial A (succ i) ⋏
      multinomial A (succ i) ≐ multinomial A i * binom (totalDegree A i+entry A i) (totalDegree A i) := by
  have e := multiFact_succ (Γ := Γ) A i
  have pos := le_congr (.eqRefl _) e.eqSymm
    (Common.one_le_mul _ _ ih.andE₁ (LeanProofs.IPRA.Probability.SortingBound.fact_pos _))
  have f : Γ ⊢[PRAAx] fact (totalDegree A (succ i)) ≐ multiFact A (succ i) *
      (multinomial A i * binom (totalDegree A i+entry A i) (totalDegree A i)) := by
    refine (congrAp2 factF (degree_succ _ _) (.eqRefl _)).eqTrans ((split_factorial _ _).eqTrans ?_)
    ipra_rw [ih.andE₂,e]
    ipra_ring
  have q := Division.quo_eq_mul (Common.pos_of_one_le pos) f
  exact .andI (.andI pos (f.eqTrans (congrMul (.eqRefl _) q.eqSymm))) q

theorem multinomial_exact (A N : PTm n) : Γ ⊢[PRAAx] exactFactorial A N := by
  ipra_induct_upto N (by unfold exactFactorial; exact ⟨le_QF _ _,trivial⟩) using [subst_exactFactorial]
  · exact initial _
  · ipra_step [ih,_hi] using [subst_exactFactorial]
    exact (advance _ _ ih).andE₁

theorem multinomial_succ (A i : PTm n) :
    Γ ⊢[PRAAx] multinomial A (succ i) ≐
      multinomial A i * binom (totalDegree A i+entry A i) (totalDegree A i) :=
  (advance _ _ (multinomial_exact _ _)).andE₂

#print axioms degree_zero
#print axioms degree_succ
#print axioms coordinate_bound
#print axioms multinomial_zero
#print axioms split_factorial
#print axioms multinomial_exact
#print axioms multinomial_succ

end LeanProofs.IPRA.Combinatorics.Multinomial
