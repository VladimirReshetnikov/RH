import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveRow
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Room for the first p + 1 coefficients in both slope packets

The inert degree is (p−1)(p+1). In the ramified case the degree
exceeds p+1 by p−3, and the branch guard rules out the prime two.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open TerminalJetExponential (inertDegree ramifiedDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_width (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (p+one) (inertDegree p) :=
  le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (p+one) (Common.one_le_monus_of_lt one p hp.andE₁))

theorem ramified_width (p : PTm n) (hp : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (p+one) (ramifiedDegree p) := by
  unfold ramifiedDegree
  refine le_of_eq_add (d := monus p (succ two)) ?_
  ipra_lc natEq (eq_add_of_le hp) - 2 * natEq (eq_add_of_le (le_trans (Common.one_le_succ two) hp))

theorem ramified_width_of_guard (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (guard : Γ ⊢[PRAAx] CurveBranch.ramified.guard p) :
    Γ ⊢[PRAAx] le (p+one) (ramifiedDegree p) :=
  ramified_width p (PhiLower.three_le_of_odd_prime hp guard)

#print axioms inert_width
#print axioms ramified_width
#print axioms ramified_width_of_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
