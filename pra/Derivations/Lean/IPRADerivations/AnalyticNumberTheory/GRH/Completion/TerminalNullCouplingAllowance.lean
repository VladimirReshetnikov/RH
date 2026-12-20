import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalar

/-! Clear the prime part of the common denominator, crediting any power of the prime already in the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)
open TerminalJetExponential (divisor divisor_positive)
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_scale_paid (p D d L c k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] integral p c)
    (paid : Γ ⊢[PRAAx] le (scaleCredit p D d L + val p (divisor p L))
      (k + scaleDebit p D d L)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) (unitScale p D d L c)) :=
  RationalNaturalFractions.integral_scaled_fraction _ _ _ _ _ _ hp (divisor_positive p L hp) hc paid

theorem unit_scale_integral (p D d L c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (scaleCredit p D d L + val p (divisor p L))))
      (unitScale p D d L c)) :=
  unit_scale_paid _ _ _ _ _ _ hp hc (le_add_right _ _)

theorem unit_scale_net (p D d L c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (monus
      (scaleCredit p D d L + val p (divisor p L)) (scaleDebit p D d L)))) (unitScale p D d L c)) :=
  unit_scale_paid _ _ _ _ _ _ hp hc
    (le_congr (.eqRefl _) (add_comm _ _) (Common.le_add_monus _ _))

#print axioms unit_scale_paid
#print axioms unit_scale_integral
#print axioms unit_scale_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
