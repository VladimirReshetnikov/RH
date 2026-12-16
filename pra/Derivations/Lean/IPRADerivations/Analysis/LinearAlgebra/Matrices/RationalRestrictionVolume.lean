import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorVolume

/-! # Determinant of an operator restricted to a split image -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P T Y D S m q : PTm n}

theorem restrict_det
    (yd : Γ ⊢[PRAAx] matEq (matMul Y D m q m) P m m)
    (dy : Γ ⊢[PRAAx] matEq (matMul D Y q m q) (identityMat q) q q)
    (act : Γ ⊢[PRAAx] matEq (matMul T Y m m q) (matMul Y S m q q) m q) :
    Γ ⊢[PRAAx] rationalEq (determinant (onImage T P m) m) (determinant S q) := by
  let U := matSub T (identityMat m) m m
  have unit := matEq_trans (matMul_id_left (Γ := Γ) Y m q) (matEq_symm (matMul_id_right Y m q))
  have shift := matEq_trans (matMul_sub_left T _ Y m m q)
    (matEq_trans (matSub_congr_matEq act unit) (matEq_symm (matMul_sub_right Y S _ m q q)))
  refine rationalEq_trans (determinant_congr_matEq _ _ m ?_) (det_extension S dy)
  refine matAdd_congr_matEq (matEq_refl _ m m) (matEq_trans (matMul_congr_right U m m m (matEq_symm yd)) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc U Y D m m q m)) (matMul_congr_left D m q m shift)

#print axioms restrict_det

end LeanProofs.IPRA.Analysis.RationalBlockRank
