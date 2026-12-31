import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDirectSum

/-! # Orthogonal direct sums of regular isometries -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat blockDiagMat_mul determinant_blockDiag)
open RationalBlockRank (blockDiag_field)
open RationalBlockTriangular (matEq_blockDiagMat transpose_blockDiagMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (trace_append)
open RationalPrimeValuation (subst_nonzero nonzero_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a H U V h A B : PTm n}

theorem isometry_direct_sum (ha : Γ ⊢[PRAAx] isometry E a H U h A)
    (hb : Γ ⊢[PRAAx] isometry E a H V h B) :
    Γ ⊢[PRAAx] isometry E a H (U+V) h (blockDiagMat A B (U*h) (V*h)) := by
  have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  refine .andI (.andI (blockDiag_field ha.andE₁.andE₁ hb.andE₁.andE₁) ?_) ?_
  · ipra_rw [dim] using [subst_nonzero,subst_determinant,subst_blockDiagMat]
    exact nonzero_of_rationalEq (nonzero_multiply ha.andE₁.andE₂ hb.andE₁.andE₂)
      (determinant_blockDiag A B (U*h) (V*h))
  · ipra_rw [dim] using [subst_matEq,subst_metricGram,subst_blockMetric,subst_blockDiagMat]
    have split := trace_append (Γ := Γ) H U V h
    have left := matEq_trans (matEq_matMul (transpose_blockDiagMat A B (U*h) (V*h)) split)
      (blockDiagMat_mul _ _ _ _ _ _)
    unfold metricGram
    have both := matEq_trans
      (matMul_congr_left (blockDiagMat A B (U*h) (V*h)) _ _ (U*h+V*h) left)
      (blockDiagMat_mul _ _ _ _ _ _)
    exact ipra_chain matEq_trans [both,matEq_blockDiagMat ha.andE₂ hb.andE₂,matEq_symm split]

theorem isometry_border (V : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isometry E a H U h A) :
    Γ ⊢[PRAAx] isometry E a H (U+V) h
      (blockDiagMat A (identityMat (V*h)) (U*h) (V*h)) :=
  isometry_direct_sum ha (identity_isometry H V alg)

#print axioms isometry_direct_sum
#print axioms isometry_border

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
