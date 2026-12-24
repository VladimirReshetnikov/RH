import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixMagnitude

/-! # Stability of the rational determinant

For two square arrays bounded entrywise by B, a uniform perturbation
of size P/Q changes the determinant by at most
2^N N! N (B+1)^(N−1) P/Q. This includes singular matrices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantVariation

open_ipra
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (scalarAbs)
open GaussianScalarDeterminantVariation (determinant_distance)
open RationalAbsoluteProduct (abs_le_add_difference)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (add)
open RationalDeterminantAction (det_bound)
open RationalDivision (subtract)
open RationalEmbeddedLength (entries)
open RationalFillingAction (matrix_bounds)
open RationalGaussianEmbedding (bounded_abs_iff distance_abs_iff)
open RationalMatrixMagnitude (error matrix_distances)
open RationalOrderLaws (rationalLE_add_nonneg)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C N B P Q : PTm n}

theorem absolute_bound (h : Γ ⊢[PRAAx] entries A N N B) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant A N)) (fraction (pw (N*B) N) one) :=
  (bounded_abs_iff _ _ (le_refl one)).iffMp (det_bound (le_refl N) h)

theorem difference (hQ : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] entries A N N B) (hc : Γ ⊢[PRAAx] entries C N N B)
    (close : Γ ⊢[PRAAx] error A C N N (fraction P Q)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (determinant A N) (determinant C N)))
      (fraction (sensitivity N B * P) Q) := by
  apply (distance_abs_iff _ _ _ hQ).iffMp
  exact distance_congr (determinant_embedding _ _).eqSymm (determinant_embedding _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (determinant_distance _ _ _ _ _ _ hQ
      (matrix_bounds ha) (matrix_bounds hc) (matrix_distances hQ close))

theorem upper (hQ : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] entries A N N B) (hc : Γ ⊢[PRAAx] entries C N N B)
    (close : Γ ⊢[PRAAx] error A C N N (fraction P Q)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant A N))
      (add (scalarAbs (determinant C N)) (fraction (sensitivity N B * P) Q)) :=
  transitive (abs_le_add_difference _ _) (rationalLE_add_nonneg (reflexive _) (difference hQ ha hc close))

#print axioms absolute_bound
#print axioms difference
#print axioms upper

end LeanProofs.IPRA.Analysis.RationalDeterminantVariation
