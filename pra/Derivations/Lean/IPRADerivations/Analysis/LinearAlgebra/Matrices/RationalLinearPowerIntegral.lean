import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralPowerRoot

/-! # Local integrality from a characteristic constant term

For a p-integral matrix of positive dimension m, an equality between
its characteristic constant term and x^m forces x to be p-integral
when x is given in reduced form. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_symm)
open RationalMatrixAlgebra (integralRect integral_of_rationalEq)
open RationalNormalForm (wellFormed)
open RationalPrimeValuation (integral_of_power)
open RationalScalarPowerGaussianEmbedding (power power_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m x : PTm n}

theorem integral_of_constant_power (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hx : Γ ⊢[PRAAx] wellFormed x)
    (e : Γ ⊢[PRAAx] rationalEq (coeff A m m) (power x m)) :
    Γ ⊢[PRAAx] integral p x :=
  integral_of_power hp hm hx (integral_of_rationalEq hp (power_canonical x m)
    (rationalEq_symm e) (coeff_integral hp ha (le_refl m)))

#print axioms integral_of_constant_power

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
