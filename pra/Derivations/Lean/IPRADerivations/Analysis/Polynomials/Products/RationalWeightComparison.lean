import IPRADerivations.Analysis.Polynomials.Products.RationalFrameQuotient

/-! # Weaken local coefficient estimates by an integral ratio

To replace the current nonzero multiplier by a prescribed one it
suffices that the ratio is integral at the chosen prime. Neither
multiplier needs to be integral on its own. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open RationalDivision (divide multiply_divide_cancel reciprocal reciprocal_guard subst_reciprocal)
open RationalNormalForm (normalize_fixed_point)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b x A h k l d C m : PTm n}

namespace RationalWeightedLocal

def weightLe (p a b : PTm n) := nonzero a ⋏ integral p (divide b a)

ipra_subst weightLe [subst_nonzero,subst_integral,divide,subst_reciprocal]

theorem weaken (hp : Γ ⊢[PRAAx] prime p) (hab : Γ ⊢[PRAAx] weightLe p a b)
    (src : Γ ⊢[PRAAx] weighted p a x) : Γ ⊢[PRAAx] weighted p b x := by
  refine cancel_factor hab.andE₁ (congr _ (multiply_commutative _ _) (.eqRefl _) ?_)
  exact RationalIntegralBuffers.transfer _ (multiply_associative _ _ _)
    (integral_multiply _ _ _ hp hab.andE₂ src)

theorem weaken_coefficients (hp : Γ ⊢[PRAAx] prime p) (hab : Γ ⊢[PRAAx] weightLe p a b)
    (src : Γ ⊢[PRAAx] coefficients p a C m) : Γ ⊢[PRAAx] coefficients p b C m := by
  unfold coefficients
  ipra_enter [hi] with [hp,hab,src] using [subst_prime,subst_weightLe,subst_coefficients,
    subst_weighted,subst_entry]
  exact weaken hp hab (get _ _ _ _ _ src hi)

theorem split_reciprocal (a : PTm n) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] multiply b (divide (reciprocal a) b) ≐ reciprocal a :=
  (multiply_commutative _ _).eqTrans ((multiply_divide_cancel _ _ hb).eqTrans
    (normalize_fixed_point _ (reciprocal_guard _)))

end RationalWeightedLocal

open RationalWeightedLocal (weightLe subst_weightLe weaken_coefficients subst_coefficients)

theorem RationalIntegralColumns.weaken_tail (hp : Γ ⊢[PRAAx] prime p)
    (hab : Γ ⊢[PRAAx] weightLe p a b) (src : Γ ⊢[PRAAx] weightedTail p a A h k l d) :
    Γ ⊢[PRAAx] weightedTail p b A h k l d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,low] with [hp,hab,src] using [subst_prime,subst_weightLe,subst_weightedTail,
    subst_cell,subst_coefficients]
  exact weaken_coefficients hp hab (weighted_at src hi hj low)

#print axioms RationalWeightedLocal.weaken_coefficients
#print axioms RationalWeightedLocal.split_reciprocal
#print axioms RationalIntegralColumns.weaken_tail

end LeanProofs.IPRA.Analysis
