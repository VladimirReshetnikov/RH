import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteHadamard
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalRepeatedProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareMajorant

/-! # Uniform column bounds for square rational matrices

Hadamard's inequality in the identity metric bounds the square of
the determinant by the Nth power of a common squared column bound.
The estimate also covers zero-dimensional and singular matrices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalUniformHadamard

open_ipra
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix determinant_gram)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_multiply_congr
  rationalEq_refl rationalEq_multiply_one_left)
open RationalMatrixAlgebra (identityMat determinant_identityMat)
open RationalOrderLaws (rationalLE_of_rationalEq)
open RationalPositiveDefiniteHadamard (gramDiagonalCaps symmetric_positive_gram_hadamard)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A N c d H : PTm n}

theorem square (caps : Γ ⊢[PRAAx] gramDiagonalCaps (var 1) (gramMatrix (identityMat N) A N) N H) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant A N) (determinant A N)) (power H N) := by
  have h := symmetric_positive_gram_hadamard _ _ _ _ _
    (RationalIdentityMetric.sym N) (RationalIdentityMetric.pivots N) caps
  have p := RationalFiniteProduct.constant_product (Γ := Γ) (var 1) N H H (by
    ipra_enter [_hi]
    exact .eqRefl _)
  refine rationalLE_of_rationalEq ?_ (rationalEq_of_eq p) h.andE₂
  exact ipra_chain rationalEq_trans [determinant_gram _ _ _,
    rationalEq_multiply_congr (determinant_identityMat _) (rationalEq_refl _),
    rationalEq_multiply_one_left _]

theorem absolute (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le d c)
    (caps : Γ ⊢[PRAAx] gramDiagonalCaps (var 1) (gramMatrix (identityMat N) A N) N (fraction c d)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant A N)) (fraction (pw c N) (pw d N)) :=
  RationalSquareMajorant.absolute_of_square hd hc (square caps)

#print axioms square
#print axioms absolute

end LeanProofs.IPRA.Analysis.RationalUniformHadamard
