import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinateDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry

/-! # A nontrivial kernel degree at a prime is at least the prime

The degree divides p^d. If it were smaller than p, it would also
be coprime to p^d and hence equal to one. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T p S R H I J L : PTm n}

theorem kernel_degree_prime_lower_of_integer (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integerRect T d one)
    (large : Γ ⊢[PRAAx] le two (kernelDegree E A d T p)) :
    Γ ⊢[PRAAx] le p (kernelDegree E A d T p) := by
  have dv := kernel_divides_power ord a it (le_of_lt hp.andE₁)
  ipra_cases (lt_or_le (kernelDegree E A d T p) p) as [small,bound] with [hp,large,dv]
  · have cop := gcd_prime hp (Common.not_dvd_of_lt (le_of_lt large) small)
    have eq := (Gcd.gcd_of_dvd dv).eqSymm.eqTrans (coprime_pow_left cop d)
    exact le_lt_absurd _ (le_congr eq.eqSymm (.eqRefl _) (le_refl one)) large
  · exact bound

theorem kernel_degree_prime_lower (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] prime p)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R p H I J L)
    (large : Γ ⊢[PRAAx] le two (kernelDegree E A d T p)) :
    Γ ⊢[PRAAx] le p (kernelDegree E A d T p) :=
  kernel_degree_prime_lower_of_integer ord a hp pair.andE₁ large

#print axioms kernel_degree_prime_lower_of_integer
#print axioms kernel_degree_prime_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
