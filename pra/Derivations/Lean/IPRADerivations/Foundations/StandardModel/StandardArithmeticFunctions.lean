import IPRADerivations.Foundations.StandardModel.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient

/-!
# Halving, parity and the totient in the standard model

The object division identity determines both the quotient and remainder
at two. Summing the unit indicator computes Euler's totient. Membership
in the range supplies positivity wherever a gcd is evaluated, and the
sum is empty at modulus zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.StandardArithmeticFunctions

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardEuclideanReading (eval_eqb eval_gcd)

variable {k : Nat}

/-- Integer quotient and remainder on dividing by two. -/
theorem eval_half_par (x : PTm k) (e : Fin k → Nat) :
    termValue (half x) e = termValue x e / 2 ∧ termValue (par x) e = termValue x e % 2 := by
  have h := eval_eq e (half_par x)
  rw [eval_add, eval_mul, eval_two] at h
  have c : termValue (par x) e = 0 ∨ termValue (par x) e = 1 :=
    naturalTerms_sound (par_cases (Γ := []) x) e (by simp)
  omega

/-- The bounded sum defining `Totient.phi` counts coprime residues. -/
theorem eval_phi (q : PTm k) (e : Fin k → Nat) :
    termValue (Totient.phi q) e = (termValue q e).totient := by
  rw [Totient.phi, eval_sumF, Nat.totient_eq_card_coprime]
  calc
    _ = ∑ i ∈ Finset.range (termValue q e), if (termValue q e).Coprime i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h : 0 < termValue (var 1 : PTm 2) ![i, termValue q e] :=
        Nat.lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.mp hi)
      rw [Totient.totBody, eval_eqb, eval_gcd _ _ _ h]
      exact if_congr Nat.coprime_comm rfl rfl
    _ = _ := Finset.sum_boole _ _

end LeanProofs.IPRA.Foundations.StandardArithmeticFunctions
