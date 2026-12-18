import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalValueClearing
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport

/-! # Prime support from factorial divisibility

A denominator may exceed the prime cutoff by an arbitrary factor.
It is enough for its uncancelled part to divide a power of a factorial
below the cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open FactorialSupport (not_dvd_of_factorial_power)
open FactorVector (subst_dvd)
open Primes (prime fact_pos)
open Products (fact)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalValueClearing (fraction subst_fraction fraction_value)
open ValuationAdd (val_mono)
open ValuationMul (val_mul val_zero_of_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A B m k N : PTm n}

theorem integralTail_of_factorial (small : Γ ⊢[PRAAx] lt m N)
    (div : Γ ⊢[PRAAx] dvd (denominatorOf q) (pw (fact m) k)) :
    Γ ⊢[PRAAx] integralTail q N := by
  unfold integralTail
  ipra_enter [hp,hn] with [small,div] using [subst_dvd,subst_denominatorOf,fact,pw]
  exact not_dvd_of_factorial_power _ _ _ _ hp (le_trans small hn)
    (Common.pos_of_one_le (denominator_positive _)) div

theorem fraction_tail (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] lt m N) (div : Γ ⊢[PRAAx] dvd B (A*pw (fact m) k)) :
    Γ ⊢[PRAAx] nonnegativeTail (fraction A B) N := by
  unfold nonnegativeTail
  ipra_enter [hp,hn] with [ha,hb,small,div] using [subst_dvd,fact,pw,subst_fraction]
  ipra_scope p sh Δ shifting [m,k,A]
  have h := Common.pos_pw (Γ := Δ) (fact_pos m') k'
  have v := val_mono hp.andE₁ (Common.pos_of_one_le hb)
    (Common.pos_mul (Common.pos_of_one_le ha) h) div
  have z := val_zero_of_not_dvd hp.andE₁ h
    (not_dvd_of_factorial_power _ _ _ _ hp (le_trans small hn) h
      (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' h))
  have prod := val_mul hp (Common.pos_of_one_le ha) h
  have e := (fraction_value hp ha hb).andE₂
  ipra_zle [m',k',Syn.shift] sl v with ZT.toZ_eq e - natEq prod - natEq z

#print axioms integralTail_of_factorial
#print axioms fraction_tail

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
