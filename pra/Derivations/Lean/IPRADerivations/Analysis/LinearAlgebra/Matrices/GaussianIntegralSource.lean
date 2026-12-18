import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Exact clearing after realification

Realification of a real table repeats its entries in a tensor with
the identity. Normalizing by the number of rows then costs just that
number times any given denominator for the original entries. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianMatrixEnergy (realified realified_matrix)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalDivision (reciprocal rationalEq_refl rationalEq_of_eq)
open RationalIntegralBlocks (integerRect integer_rect_of_matEq integer_kron integer_identity)
open RationalKroneckerProduct (matKron_scale_left)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq wellFormedRect_scaleMat scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalNaturalScaling (divide_scale)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A W c N s d : PTm n}

theorem GaussianMatrixEnergy.integer_realified_matrix
    (h : Γ ⊢[PRAAx] integerRect (scaleMat c A N s) N s) :
    Γ ⊢[PRAAx] integerRect (scaleMat c (realified (matrix A N s) N s) (N*two) (s*two))
      (N*two) (s*two) :=
  integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (realified_matrix A N s))
      (matEq_symm (matKron_scale_left _ _ _ _ _ _ _))) (integer_kron h (integer_identity _))

namespace RationalProjectedEnergy.Regular.Span

theorem integer_normalized_source (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) (realified W N s) (N*two) (s*two))
      (N*two) (s*two)) :
    let Z := realified (normalizedSource (natCode (N*d)) W N s) N s
    Γ ⊢[PRAAx] integerRect (scaleMat (reciprocal (natCode N)) Z (N*two) (s*two))
      (N*two) (s*two) := by
  intro Z
  have first := matEq_trans (realified_normalized (Γ := Γ) (natCode (N*d)) W N s)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply N d).eqSymm)
      (matEq_refl _ _ _)) (matEq_symm (scaleMat_scaleMat _ _ _ _ _)))
  exact integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) first) (divide_scale _ _ _ _ hn)) h

#print axioms GaussianMatrixEnergy.integer_realified_matrix
#print axioms integer_normalized_source

end RationalProjectedEnergy.Regular.Span
end LeanProofs.IPRA.Analysis
