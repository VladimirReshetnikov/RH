import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.SequenceBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Checking integrality through a finite set of primes

Each denominator is at most the successor of the matrix code.
If it exceeds one, its least prime divisor witnesses failure of
one of the local integrality tests. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

open_ipra
open LeanProofs.IPRA.Foundations.SequenceBounds (entry_le_code second_projection_le)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_dvd' lpf_prime')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra (integralRect subst_integralRect integralRect_at)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A m i j : PTm n}

def primeTests (A m : PTm n) := Fm.all
  (le (var 0) (succ (Syn.shift A)) ⟶ prime (var 0) ⟶
    integralRect (var 0) (Syn.shift A) (Syn.shift m) (Syn.shift m))

ipra_subst primeTests [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_integralRect]

theorem denominator_bound (A i j : PTm n) :
    Γ ⊢[PRAAx] le (denominatorOf (cell A i j)) (succ A) :=
  Order.succ_le_succ (le_trans (second_projection_le _)
    (le_trans (entry_le_code _ j) (entry_le_code A i)))

theorem integral_at_prime {p : PTm n} (h : Γ ⊢[PRAAx] primeTests A m)
    (bound : Γ ⊢[PRAAx] le p (succ A)) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p A m m := by
  ipra_elim h at p with [bound,hp] using [primeTests,subst_prime,subst_integralRect]

theorem unit_denominator (h : Γ ⊢[PRAAx] primeTests A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] denominatorOf (cell A i j) ≐ one := by
  let d := denominatorOf (cell A i j)
  ipra_rcases lt_or_le one d as large | small with [h,hi,hj]
  · have hp := lpf_prime' large
    have bound := dvd_le' (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁))
      (lpf_dvd' large) (Common.pos_of_one_le (denominator_positive _))
    have t := integral_at_prime h (le_trans bound (denominator_bound A i j)) hp
    exact .botE _ ((integralRect_at t hi hj).impE (lpf_dvd' large))
  exact le_antisymm small (denominator_positive _)

theorem integer_of_prime_tests (h : Γ ⊢[PRAAx] primeTests A m) :
    Γ ⊢[PRAAx] integerMatrix A m := by
  ipra_enter [hi,hj] with [h] using [integerMatrix,integerRow,subst_denominatorOf,subst_cell,subst_primeTests]
  exact unit_denominator h hi hj

#print axioms denominator_bound
#print axioms integer_of_prime_tests

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
