import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalar

/-! Clear the prime part of the common denominator, crediting any power of the prime already in the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul)
open RationalPrimeValuation (val_prime_power)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)
open TerminalJetExponential (divisor divisor_positive)
open RationalIntegerNormalization (subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_scale_paid (p D d L c k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] integral p c)
    (paid : Γ ⊢[PRAAx] le (scaleCredit p D d L + val p (divisor p L))
      (k + scaleDebit p D d L)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) (unitScale p D d L c)) := by
  have hv := pw_one_le (le_trans Common.one_le_two hp.andE₁) (scaleCredit p D d L)
  have hL := divisor_positive p L hp
  have hd := Common.one_le_mul _ _ hv hL
  have eq := (val_mul hp (Common.pos_of_one_le hv) (Common.pos_of_one_le hL)).eqTrans
    (congrAdd (val_prime_power _ _ hp) (.eqRefl _))
  unfold unitScale
  refine scalar_integral _ _ _ _ hp hc ?_
  refine integral_congr _ (scale_fraction _ _ _ hd).eqSymm ?_
  have powEq : Γ ⊢[PRAAx] pw p k * pw p (scaleDebit p D d L) ≐
      pw p (k + scaleDebit p D d L) * one :=
    (pw_add _ _ _).eqSymm.eqTrans (Common.mul_one_right _).eqSymm
  ipra_rw [powEq] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact graded_fraction_integral _ _ _ _ hp hd (le_congr eq.eqSymm (.eqRefl _) paid)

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
