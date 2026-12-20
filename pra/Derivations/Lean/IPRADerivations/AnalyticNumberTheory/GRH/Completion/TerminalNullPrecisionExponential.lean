import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionCoordinates

/-! The raw numerator can absorb the entire factorial cost. Comparing
the individual coupling coordinates needs just one extra p-adic digit,
independently of the number of factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq)
open RationalPrimeCongruence (congruent)
open RationalDeterminantPrimeCongruence (sameResidueModulo)
open TerminalJetExponential (scales divisor divisor_positive divisor_value factorialCost)
open RationalIntegerNormalization (normalize)
open TerminalJetResidueProducts (equalResidues)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem precision_raise (p k e c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le c e)
    (h : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k)) :
    Γ ⊢[PRAAx] rem (pw p e * x) (pw p (k+c)) ≐ rem (pw p e * y) (pw p (k+c)) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have mul : Γ ⊢[PRAAx] pw p e * pw p k ≐ pw p (k+c)*pw p (monus e c) := by
    have en : Γ ⊢[PRAAx] e+k ≐ k+c+monus e c := by ipra_alg with [eq_add_of_le hc]
    ipra_rw [← pw_add,← pw_add,en]
  have eq := eq_add_quo_of_rem_eq (pw_pos' pos k) h
  refine rem_eq_of_eq (pw_pos' pos (k+c)) (k₁ := pw p (monus e c) * quo y (pw p k))
    (k₂ := pw p (monus e c) * quo x (pw p k)) ?_
  ipra_lc 𝔞 (pw p e) * natEq eq - 𝔞 (quo y (pw p k)) * natEq mul + 𝔞 (quo x (pw p k))*natEq mul

theorem precision_exponential_numerator (p k m x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem x (pw p (k+factorialCost p m)) ≐
      rem y (pw p (k+factorialCost p m))) :
    Γ ⊢[PRAAx] congruent (pw p k) (normalize (ZT.ofNat x) (divisor p m))
      (normalize (ZT.ofNat y) (divisor p m)) := by
  apply precision_natural_fraction _ _ _ _ _ hp (divisor_positive p m hp)
  ipra_rw [divisor_value p m hp]
  exact h

theorem precision_exponential (p k W D I C A X Y m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (hx : Γ ⊢[PRAAx] gradedList p W D I A X m)
    (h : Γ ⊢[PRAAx] equalResidues (pw p (succ k)) m X Y) :
    Γ ⊢[PRAAx] sameResidueModulo p (pw p k) (gradedExponentialTerm p W D A X m)
      (gradedExponentialTerm p W D A Y m) := by
  have hy := precision_graded_list _ _ _ _ _ _ _ _ _ hp hx h
  refine .andI (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW scale hI hx)
    (.andI (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW scale hI hy) ?_)
  unfold gradedExponentialTerm
  apply precision_exponential_numerator _ _ _ _ _ hp
  ipra_rw [graded_numerator _ _ _ _ _ _ _ hx,graded_numerator _ _ _ _ _ _ _ hy]
  exact precision_raise _ _ _ _ _ _ hp (graded_exponential_cover p W D I C A m hp hW scale hI)
    (precision_graded_output _ _ _ _ _ _ _ _ hp h)

#print axioms precision_raise
#print axioms precision_exponential_numerator
#print axioms precision_exponential

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
