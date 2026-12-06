import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorBezout

/-! # The exact rational norm for a factor of the original root-of-unity polynomial -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicPowerFactorEmbeddingCap

open_ipra
open GaussianPowerFactorBezout (leftWitness rightWitness bezout_of_power_factor)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalPolynomialProduct (product)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial cofinalValueCaps root_product_bound_of_exact_samples)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

/-- The cofactor in the original root-of-unity binomial provides the
separation certificate at the same stages as the retained scalar cap. -/
theorem root_product_bound_of_power_factor (F G H m M k U V K : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M)
    (factorization : Γ ⊢[PRAAx] product (polynomial F m) H m M ≐
      GaussianRationalPowerMinusOne.polynomial (succ k))
    (caps : Γ ⊢[PRAAx] cofinalValueCaps F G (leftWitness H M k) (rightWitness H k) m U V K) :
    Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m (pw U m) (pw V m) one :=
  root_product_bound_of_exact_samples F G (leftWitness H M k) (rightWitness H k) m U V K h hV
    (bezout_of_power_factor (polynomial F m) H m M k
      (GaussianPolynomialMonicCompanion.monic_length (coefficientRows F m) m (embed scalarZero)) hH factorization)
    caps

end LeanProofs.IPRA.Analysis.RationalMonicPowerFactorEmbeddingCap
