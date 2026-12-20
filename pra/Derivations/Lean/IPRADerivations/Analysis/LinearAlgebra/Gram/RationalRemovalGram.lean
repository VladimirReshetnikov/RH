import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsotropicListIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalSplit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric

/-! # Removing isotropic columns preserves the form on their orthogonal space

The maps supplying the coefficients on the two sides can be different.
In particular, no splitting or integrality is required here. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalFrameIndex (removeColumns read_remove)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalSplit (cross_symm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J X Y U b p q k : PTm n}

theorem remove_left (X R p : PTm n)
    (uy : Γ ⊢[PRAAx] matEq (cross J U Y b k q) (zeroMat k q) k q) :
    Γ ⊢[PRAAx] matEq (cross J (removeColumns X U R b p k) Y b p q) (cross J X Y b p q) p q := by
  unfold cross at uy ⊢
  unfold removeColumns
  ipra_mat_expr [uy]

theorem remove_cross (R S : PTm n)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (xu : Γ ⊢[PRAAx] matEq (cross J X U b p k) (zeroMat p k) p k)
    (uy : Γ ⊢[PRAAx] matEq (cross J U Y b k q) (zeroMat k q) k q) :
    Γ ⊢[PRAAx] matEq (cross J (removeColumns X U R b p k) (removeColumns Y U S b q k) b p q)
      (cross J X Y b p q) p q :=
  matEq_trans (remove_left X R p (matEq_trans (read_remove Y S q uu) uy)) (read_remove Y S q xu)

theorem remove_gram (R : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (ux : Γ ⊢[PRAAx] matEq (cross J U X b k p) (zeroMat k p) k p) :
    Γ ⊢[PRAAx] matEq (metricGram J (removeColumns X U R b p k) b p) (metricGram J X b p) p p :=
  remove_cross R R uu (cross_symm _ _ _ _ _ _ sj ux) ux

#print axioms remove_left
#print axioms remove_cross
#print axioms remove_gram

end LeanProofs.IPRA.Analysis.RationalBorderMetric
