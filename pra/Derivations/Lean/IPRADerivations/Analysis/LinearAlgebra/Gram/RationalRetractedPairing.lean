import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # Pairings on the span of a retracted list

A common block and a retained list suffice to test orthogonality
against every column in their span. No symmetry or rank condition
on the ambient form is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalBorderPairing (orthogonal_hcat_left)
open RationalFrameIndex (removeColumns)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {J A X F V U W R d p q m k : PTm n}

theorem cross_on_span (J V m : PTm n)
    (span : Γ ⊢[PRAAx] matEq (matMul A X d p q) F d q) :
    Γ ⊢[PRAAx] matEq (cross J F V d q m)
      (matMul (transpose X p q) (cross J A V d p m) q p m) q m := by
  have adj := matEq_trans (matEq_symm (transpose_congr_matEq span)) (transpose_matMul _ _ _ _ _)
  have rows := matEq_trans (matMul_congr_left J _ _ _ adj)
    (matMul_assoc _ _ J q p d d)
  exact matEq_trans (matMul_congr_left V _ _ _ rows) (matMul_assoc _ _ V q p d m)

theorem retracted_perp
    (span : Γ ⊢[PRAAx] matEq (matMul (hcatMat U (removeColumns W U R d p k) d k p) X
      d (k+p) q) F d q)
    (uv : Γ ⊢[PRAAx] matEq (cross J U V d k m) (zeroMat k m) k m)
    (wv : Γ ⊢[PRAAx] matEq (cross J W V d p m) (zeroMat p m) p m) :
    Γ ⊢[PRAAx] matEq (cross J F V d q m) (zeroMat q m) q m := by
  have both := orthogonal_hcat_left J U _ V d k p m uv (matEq_trans (remove_left W R p uv) wv)
  exact matEq_trans (cross_on_span J V m span)
    (matEq_trans (matMul_congr_right _ _ _ _ both) (matMul_zero_right _ _ _ _))

#print axioms cross_on_span
#print axioms retracted_perp

end LeanProofs.IPRA.Analysis.RationalBorderMetric
