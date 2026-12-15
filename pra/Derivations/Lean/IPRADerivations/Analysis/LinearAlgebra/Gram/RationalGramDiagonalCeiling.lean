import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteHadamard
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalOrderCeiling

/-! # An integer ceiling from the diagonal of a rational Gram matrix

The test uses the product of the actual squared column norms. It needs
neither auxiliary column bounds nor a choice of common denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGramDiagonalCeiling

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalOrderCeiling (cross_of_order)
open RationalPositiveDefiniteHadamard (symmetric_positive_gram_diagonal_hadamard)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalTriangularDeterminant (diagonalProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the product test from the diagonal to the determinant, including
dimension zero. Nonsingularity of the basis gives nonvanishing separately. -/
theorem gram_diagonal_ceiling (H Y m bot top : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric H m) (pos : Γ ⊢[PRAAx] positivePivots H m)
    (basis : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (test : let u := diagonalProduct (gramMatrix H Y m) m
            Γ ⊢[PRAAx] le (zabs (numeratorOf u)*bot) (top*denominatorOf u)) :
    let q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero q ⋏ le (zabs (numeratorOf q)*bot) (top*denominatorOf q) := by
  have nz := (gram_matrix_value two H Y m LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two
    (symmetric_positive_nonzero H m sym pos) basis).andE₁
  have bounds := symmetric_positive_gram_diagonal_hadamard H Y m sym pos
  exact .andI nz (cross_of_order _ _ bot top bounds.andE₁ bounds.andE₂ test)

#print axioms gram_diagonal_ceiling

end LeanProofs.IPRA.Analysis.RationalGramDiagonalCeiling
