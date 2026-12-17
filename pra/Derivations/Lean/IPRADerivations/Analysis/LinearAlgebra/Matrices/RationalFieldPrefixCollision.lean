import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixCollision
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockHcat
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldRowBlocks

/-! # Field coefficients at the first dependent prefix

Use the field-linear projection for the longer joint prefix and
test independence on the shorter one over the rationals. The first
new coefficient is an entire block row of a field matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockMatrices (subMat subst_subMat subst_hcatMat)
open RationalBlockRank (projection projection_columns projection_nontrivial projection_field
  slice_in_field row_field hcat_field)
open RationalBlockTriangular (zeroMat subst_matNeg)
open RationalMatrixAlgebra
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B d u v t j h : PTm n}

namespace RationalBlockRank

theorem prefix_rows (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (small : Γ ⊢[PRAAx] le t u) :
    Γ ⊢[PRAAx] isBlockAlgMat E a t v h (subMat A zero zero (t*h) (v*h)) := by
  have slice := slice_in_field ha (le_congr (zero_add t).eqSymm (.eqRefl u) small)
    (le_congr (zero_add v).eqSymm (.eqRefl v) (le_refl v))
  ipra_rw [zero_mul h] at slice using [subst_isBlockAlgMat,subst_subMat]
  exact slice

theorem prefix_cols (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (small : Γ ⊢[PRAAx] le t v) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u t h A := by
  have slice := slice_in_field ha (le_congr (zero_add u).eqSymm (.eqRefl u) (le_refl u))
    (le_congr (zero_add t).eqSymm (.eqRefl v) small)
  ipra_rw [zero_mul h] at slice using [subst_isBlockAlgMat,subst_subMat]
  exact isBlockAlgMat_congr_matEq (matEq_subMat_zero_id _ _ _) slice

end RationalBlockRank

namespace RationalTailSystem

theorem system_field (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (small : Γ ⊢[PRAAx] le t v) (width : Γ ⊢[PRAAx] d ≐ t*h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u (t+t) h (system B A (u*h) d d) := by
  unfold system
  ipra_rw [width] using [subst_isBlockAlgMat,subst_hcatMat,subst_matNeg,subst_subMat]
  have sub := isBlockAlgMat_congr_matEq (matEq_symm (matEq_subMat_zero_id _ _ _))
    (RationalBlockRank.prefix_cols hb small)
  exact hcat_field (RationalBlockRank.prefix_cols ha small) (isBlockAlgMat_neg sub)

theorem field_collision (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (small : Γ ⊢[PRAAx] lt j v)
    (sep : Γ ⊢[PRAAx] independent A B (u*h) (j*h))
    (hit : Γ ⊢[PRAAx] neg (independent A B (u*h) (j*h+h))) :
    let w := j*h+h
    let k := succ j+succ j
    let M := system B A (u*h) w w
    let P := projection M u k h
    let C := newRows (firstRows P w (k*h)) (j*h) h (k*h)
    let D := newRows (secondRows P w (k*h)) (j*h) h (k*h)
    Γ ⊢[PRAAx] isBlockAlgMat E a one k h C ⋏ occurs A B C D (u*h) (j*h) h (k*h) ⋏
      neg (matEq C (zeroMat h (k*h)) h (k*h) ⋏ matEq D (zeroMat h (k*h)) h (k*h)) := by
  intro w k M P C D
  have width : Γ ⊢[PRAAx] w ≐ succ j*h := by unfold w; ipra_ring
  have cols : Γ ⊢[PRAAx] w+w ≐ k*h := by unfold w k; ipra_ring
  have alg := system_field ha hb small width
  have ker := projection_columns field alg cols
  have nz := projection_nontrivial (u := u) (.eqRefl (u*h)) cols hit
  refine .andI ?_ (prefix_collision sep ker nz)
  have top := RationalBlockRank.prefix_rows (projection_field field alg) (le_add_right (succ j) (succ j))
  unfold C newRows firstRows
  ipra_rw [width] using [subst_isBlockAlgMat,subst_subMat]
  exact row_field top (le_refl (succ j))

#print axioms RationalBlockRank.prefix_rows
#print axioms RationalBlockRank.prefix_cols
#print axioms system_field
#print axioms field_collision

end RationalTailSystem
end LeanProofs.IPRA.Analysis
