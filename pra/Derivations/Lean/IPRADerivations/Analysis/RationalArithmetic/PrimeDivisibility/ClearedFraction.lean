import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialScalar
import IPRADerivations.Core.LinearCombination
import IPRADerivations.Core.RewriteTactics

/-! # A prime power in the numerator clears any denominator of bounded valuation -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize)
open RationalIntegerNormalization (normalize subst_normalize normalize_integer normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (value_of_representation val_prime_power)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul val_congr not_dvd_one)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_normalized (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] integral p (normalize (ZT.ofNat zero) d) := by
  have z (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :=
    normalize_integer (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero) D hD (by ipra_lc)
  refine integral_congr p ((z d hd).eqTrans (z one (le_refl _)).eqSymm) ?_
  exact integral_normalize p one _ hp (le_refl _) (not_dvd_one hp.andE₁)

theorem graded_fraction_integral (p d k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (paid : Γ ⊢[PRAAx] le (val p d) k) :
    Γ ⊢[PRAAx] integral p (normalize (ZT.ofNat (pw p k * x)) d) := by
  ipra_cases (zero_or_succ x) as [empty,pos] with [hp,hd,paid]
  · ipra_rw [empty,mul_zero] using [subst_integral,subst_normalize,ZT.subst_ofNat]
    exact zero_normalized _ _ hp hd
  · have u := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have a := le_congr (.eqRefl _) (zabs_ofNat _).eqSymm
      (Common.one_le_mul _ _ u (Common.one_le_of_pos pos))
    have v := value_of_representation p _ d _ hp a hd (normalize_preserves_value _ d hd)
    have num := (val_congr p (zabs_ofNat _)).eqTrans
      ((val_mul hp (Common.pos_of_one_le u) pos).eqTrans (congrAdd (val_prime_power _ _ hp) (.eqRefl _)))
    apply RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp (normalize_well_formed _ _ hd)
    refine .impI (Prf.wk ?_)
    refine PolynomialBisection.zle_congr rfl (ZT.toZ_eq v.andE₂).symm ?_
    exact le_congr (zero_add _).eqSymm (num.eqSymm.eqTrans (add_zero _).eqSymm)
      (le_trans paid (le_add_right _ _))

#print axioms zero_normalized
#print axioms graded_fraction_integral

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
