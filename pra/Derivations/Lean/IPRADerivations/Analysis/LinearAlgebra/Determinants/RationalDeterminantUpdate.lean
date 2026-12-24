import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantVariation

/-! # Determinant estimates for an approximate matrix product

At a step from S to C, the matrix L gives the update C ≈ L S.
A bound on the absolute determinant of L controls the multiplicative
term. The additive error only needs entry bounds on C and L S. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantVariation

open_ipra
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_congr abs_mul abs_nonnegative)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (add multiply)
open RationalDivision (rationalEq_trans)
open RationalEmbeddedLength (entries)
open RationalMatrixAlgebra (matMul determinant_matMul)
open RationalMatrixMagnitude (error)
open RationalOrderLaws (rationalLE_add_nonneg rationalLE_mul_nonneg rationalLE_of_rationalEq_left)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C L S N B P Q c : PTm n}

theorem update (hQ : Γ ⊢[PRAAx] le one Q)
    (hc : Γ ⊢[PRAAx] entries C N N B)
    (hp : Γ ⊢[PRAAx] entries (matMul L S N N N) N N B)
    (close : Γ ⊢[PRAAx] error C (matMul L S N N N) N N (fraction P Q))
    (step : Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant L N)) c) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant C N))
      (add (multiply c (scalarAbs (determinant S N))) (fraction (sensitivity N B * P) Q)) := by
  have e := rationalEq_trans (abs_congr (determinant_matMul (Γ := Γ) L S N)) (abs_mul _ _)
  refine transitive (upper hQ hc hp close) (rationalLE_add_nonneg ?_ (reflexive _))
  exact rationalLE_of_rationalEq_left e.eqSymm
    (rationalLE_mul_nonneg (abs_nonnegative _) (abs_nonnegative _) step (reflexive _))

#print axioms update

end LeanProofs.IPRA.Analysis.RationalDeterminantVariation
