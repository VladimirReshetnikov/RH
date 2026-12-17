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
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalFrameIndex (removeColumns read_remove)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_matSub matMul_sub_left matSub_congr_matEq
  matSub_zero_right)
open RationalOrthogonalSplit (cross_symm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J X Y U b p q k : PTm n}

theorem remove_left (X R p : PTm n)
    (uy : Γ ⊢[PRAAx] matEq (cross J U Y b k q) (zeroMat k q) k q) :
    Γ ⊢[PRAAx] matEq (cross J (removeColumns X U R b p k) Y b p q) (cross J X Y b p q) p q := by
  let A := matMul R X k b p
  let B := matMul J Y b b q
  let V := matMul U A b k p
  have kill := matEq_trans (matEq_symm (matMul_assoc (transpose U b k) J Y k b b q)) uy
  have zero := matEq_trans (matMul_congr_left B p b q (transpose_matMul (Γ := Γ) U A b k p))
    (matEq_trans (matMul_assoc _ _ B p k b q)
      (matEq_trans (matMul_congr_right _ _ _ _ kill) (matMul_zero_right _ _ _ _)))
  refine matEq_trans (matMul_assoc _ J Y p b b q) (matEq_trans
    (matMul_congr_left B _ _ _ (transpose_matSub X V b p)) ?_)
  exact matEq_trans (matMul_sub_left _ _ B p b q)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ p q) zero)
      (matEq_trans (matSub_zero_right _ p q) (matEq_symm (matMul_assoc _ J Y p b b q))))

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
