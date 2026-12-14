import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNaturalRow

/-! Relate the exponential denominator and the integral root order to the rounded rational weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_well_formed)
open TerminalJetExponential (divisor divisor_positive subst_divisor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear only the exponential denominator. The local numerator still
contains the full power of the parameter. -/
def expRatio (p d L : PTm n) :=
  normalize (ZT.ofNat (pw p d * one)) (divisor p L)
ipra_subst expRatio [subst_normalize,ZT.subst_ofNat,subst_divisor]

theorem exp_ratio_integral (p d L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] le (L + L) d) : Γ ⊢[PRAAx] integral p (expRatio p d L) :=
  graded_fraction_integral _ _ _ _ hp (divisor_positive _ _ hp)
    (le_trans (divisor_cost_double _ _ hp) hL)

theorem root_fraction (p D d L : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (natCode (pw p (rootOrder p D d L))) (expRatio p d L) ≐
      multiply (natCode (pw p (d+d))) (unitScale p D d L (natCode one)) := by
  have hv := pw_one_le (le_trans Common.one_le_two hp.andE₁) (scaleCredit p D d L)
  have hd := divisor_positive p L hp
  have hc := Common.one_le_mul _ _ hv hd
  have eq := root_order_balance p D d L hD
  have e := (pw_add (Γ := Γ) p (rootOrder p D d L) (scaleCredit p D d L)).eqSymm.eqTrans
    ((congrAp2 powF eq (.eqRefl _)).eqTrans (pw_add _ _ _))
  have pair := pw_add (Γ := Γ) p d d
  unfold unitScale expRatio
  refine (scale_fraction _ _ _ hd).eqSymm.eqTrans (Prf.eqTrans ?_
    ((scale_fraction _ _ _ hc).eqTrans (multiply_congr (.eqRefl _)
      ((multiply_one_right _ (normalize_well_formed _ _ hc)).eqSymm.eqTrans
        (multiply_commutative _ _)))))
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (normalize_well_formed _ _ hc) (normalize_preserves_value _ _ hd)
    (normalize_preserves_value _ _ hc) hd hc ?_
  ipra_lc 𝔞 (pw p d * divisor p L) * natEq e - 𝔞 (pw p (scaleDebit p D d L) * divisor p L) * natEq pair

#print axioms exp_ratio_integral
#print axioms root_fraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
