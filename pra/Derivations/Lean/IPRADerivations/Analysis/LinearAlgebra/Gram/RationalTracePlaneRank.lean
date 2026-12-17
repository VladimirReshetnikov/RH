import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntersection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceWidth
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListTorsion

/-! # The reverse shared tail bounds the generator rank

The given tail is expressed in the inverse image of the transported
frame. Applying the motion returns it to the standard space. The
joint projection removes the positive transport as well as this space. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat matNeg_congr_matEq matMul_zero_left)
open RationalBorderedColumns (tailBlock)
open RationalIntegralProjection (rank rank_of_kernel_tail)
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (signedColumns signed_apply)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N g s h u X Y A C j k : PTm n}

theorem plane_rank (B : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (width : Γ ⊢[PRAAx] j+k ≐ s*h)
    (motion : Y = matMul (positiveAction B N g s h) X (u*h) (u*h) (u*h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y (u*h))) :
    let d := u*h
    let p := g*h
    let r := s*h
    let w := j+k
    let F := jointProjection (coordinates P N g s h) r h d
    let S := standardColumns p h r d
    (Γ ⊢[PRAAx] matEq (matMul (inclusions p h w)
      (vcatMat (tailBlock A j k) (zeroMat h k) w h k) d (w+h) k)
      (matMul (sourceColumns Y p h w d) (vcatMat C (zeroMat h k) w h k) d (w+h) k) d k) →
    (Γ ⊢[PRAAx] le (rank (matMul (matMul F X (r+h) d d) S (r+h) d r) (r+h) r) j) := by
  intro d p r w F S rev
  unfold w at rev
  ipra_rw [width] at rev using [subst_matEq,subst_matMul,subst_inclusions,subst_sourceColumns,subst_vcatMat]
  let Z := tailBlock A j k
  let D := signedColumns (sourceColumns Y p h r d) d r
  have same : Γ ⊢[PRAAx] matEq (matMul S Z d r k) (matMul D C d r k) d k :=
    matEq_trans (signed_apply _ Z d r h k)
      (matEq_trans (matNeg_congr_matEq rev) (matEq_symm (signed_apply _ C d r h k)))
  have lift := matEq_trans (matMul_congr_right Y _ _ _ same)
    (matEq_trans (matEq_symm (matMul_assoc Y D C d d r k))
      (matMul_congr_left C _ _ _ (restore_standard p h r nz)))
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have kill : Γ ⊢[PRAAx] matEq (matMul F S (r+h) d r) (zeroMat (r+h) r) (r+h) r :=
    joint_kernel _ total
  have eq : Γ ⊢[PRAAx] matEq (matMul F Y (r+h) d d) (matMul F X (r+h) d d) (r+h) d := by
    rw [motion]
    exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matMul_congr_left X _ _ _ (fixed_joint P N B pos total))
  refine rank_of_kernel_tail (U := A) width.eqSymm (matEq_trans (matMul_assoc _ S Z (r+h) d r k) ?_)
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm eq))
    (matEq_trans (matMul_assoc F Y _ (r+h) d d k) (matEq_trans (matMul_congr_right F _ _ _ lift) ?_))
  exact matEq_trans (matEq_symm (matMul_assoc F S C (r+h) d r k))
    (matEq_trans (matMul_congr_left C _ _ _ kill) (matMul_zero_left _ _ _ _))

#print axioms plane_rank

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
