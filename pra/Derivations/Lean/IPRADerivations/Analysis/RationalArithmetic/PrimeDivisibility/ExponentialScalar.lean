import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum
import IPRADerivations.Probability.SortingBound

/-! After extracting T^r, with r the remainder modulo D, the m-th
exponential coefficient is p^q/(p^m m!). Its normalized denominator
is prime to p. Its actual numerator valuation and r recover the whole
base-p digit surplus. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.Analysis.ExponentialScalar

open_ipra
open LeanProofs.IPRA.Combinatorics.KummerDigits (ds)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Products (fact)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (value nonzero value_of_representation val_prime_power)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul val_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisor (p m : PTm n) := pw p m*fact m
def scalar (p D I m : PTm n) :=
  normalize (ZT.ofNat (pw p (whole p D I m))) (divisor p m)
ipra_subst divisor [fact]
ipra_subst scalar

theorem divisor_positive (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (divisor p m) :=
  Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) m) (fact_pos m)

theorem divisor_value (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (divisor p m) ≐ factorialCost p m :=
  (val_mul hp (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) m))
    (Common.pos_of_one_le (fact_pos m))).eqTrans (congrAdd (val_prime_power p m hp) (.eqRefl _))

theorem scalar_value (p D I m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (scalar p D I m) ⋏
      ZT.eq (value p (scalar p D I m)) ⟨whole p D I m,factorialCost p m⟩ := by
  let a := pw p (whole p D I m)
  have hd := divisor_positive p m hp
  have ha := le_congr (.eqRefl _) (zabs_ofNat a).eqSymm
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) (whole p D I m))
  have v := value_of_representation p (scalar p D I m) _ _ hp ha hd
    (normalize_preserves_value _ _ hd)
  have num := (val_congr p (zabs_ofNat a)).eqTrans (val_prime_power _ _ hp)
  have den := divisor_value p m hp
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂]
  simp only [ZT.toZ,natEq num,natEq den]

theorem scalar_integral (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] integral p (scalar p D I m) := by
  have e := scalar_value p D I m hp
  apply RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp
    (normalize_well_formed _ _ (divisor_positive _ _ hp))
  refine .impI (Prf.wk ?_)
  refine PolynomialBisection.zle_congr rfl (ZT.toZ_eq e.andE₂).symm ?_
  exact le_congr (zero_add _).eqSymm (add_zero _).eqSymm (whole_covers _ _ _ _ _ hp h)

theorem numerator_value (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] val p (zabs (numeratorOf (scalar p D I m)))+factorialCost p m ≐ whole p D I m := by
  have e := denominator_valuation_zero p _ hp (scalar_integral p D I C m hp h)
  exact (scalar_value p D I m hp).andE₂.eqTrans
    ((congrAdd (.eqRefl _) e).eqTrans (add_zero _))

theorem scalar_surplus (p D I C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C) :
    Γ ⊢[PRAAx] D*val p (zabs (numeratorOf (scalar p D I m)))+residue p D I m ≐ C*ds p m := by
  have div := (div_mod_at (x := rootExponent p I m) (Common.pos_of_one_le h.andE₁)).andE₁
  change Γ ⊢[PRAAx] rootExponent p I m ≐ D*whole p D I m+residue p D I m at div
  ipra_lc 𝔞 D*natEq (numerator_value p D I C m hp h) - natEq div +
    natEq (digit_surplus p D I C m hp h)

#print axioms scalar_value
#print axioms scalar_integral
#print axioms numerator_value
#print axioms scalar_surplus

end LeanProofs.IPRA.Analysis.ExponentialScalar
