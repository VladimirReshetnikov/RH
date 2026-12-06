import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorMonicQuotient

/-! # The rational norm cap at the verified root-of-unity factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicQuotientEmbeddingCap

open_ipra
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianPowerFactorBezout (leftWitness rightWitness)
open GaussianPowerFactorMonicQuotient (cofactor zeroRemainder bezout_of_zero_remainder)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianPolynomialMonicNorm (input)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial cofinalValueCaps root_product_bound_of_exact_samples)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This cap uses the actual computed quotient, with the sole factorization
check expressed as equality of the original remainder and the zero buffer. -/
theorem root_product_bound_of_zero_remainder (F G m k U V K : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (hZero : Γ ⊢[PRAAx] zeroRemainder (polynomial F m) m k)
    (caps : let H := cofactor (polynomial F m) m k
      Γ ⊢[PRAAx] cofinalValueCaps F G (leftWitness H (succ (succ k)) k) (rightWitness H k) m U V K) :
    Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m (pw U m) (pw V m) one := by
  let H := cofactor (polynomial F m) m k
  let C := coefficientRows F m
  exact root_product_bound_of_exact_samples F G (leftWitness H (succ (succ k)) k) (rightWitness H k) m U V K h hV
    (bezout_of_zero_remainder (polynomial F m) m k h.andE₁ (monic_length C m (embed scalarZero))
      (monic_head C m (embed scalarZero)) hZero) caps

end LeanProofs.IPRA.Analysis.RationalMonicQuotientEmbeddingCap
