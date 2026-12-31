import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Foundations.BoundedSyntax

/-! # Bounded syntax for a test at all primes through a cutoff -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Primes

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open Valuation (isP isP_of_prime prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allPrimeB (B : PTm n) (A : BFm (n+1)) : BFm n :=
  .all (succ B) (.imp (.eq (isP (var 0)) one) A)

theorem formula_allPrimeB (B : PTm n) {A : BFm (n+1)} {P : Fm PTm (n+1)}
    (e : formula A = P) :
    Γ ⊢[PRAAx] Fm.iff (formula (allPrimeB B A))
      (Fm.all (le (var 0) (Syn.shift B) ⟶ prime (var 0) ⟶ P)) := by
  rw [allPrimeB,formula,formula,formula,e,PTm.shift_succ]
  exact .iffAll (.iffImp
    (.iffI (.impI (Order.le_of_lt_succ .hyp0)) (.impI (Order.lt_succ_of_le .hyp0)))
    (.iffImp (.iffI (.impI (prime_of_isP .hyp0)) (.impI (isP_of_prime .hyp0))) (.iffRefl _)))

#print axioms formula_allPrimeB

end LeanProofs.IPRA.AnalyticNumberTheory.Primes
