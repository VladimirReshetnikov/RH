import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockUpdate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPivotLeft

/-! # Block algebra closure of the residual and retraction update

The selector reads one column over the algebra. The complementary
operator, the selected residual and the correction all stay in the
same algebra. No invertibility hypothesis is needed for closure. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul
  isBlockAlgMat_id isBlockAlgMat_sub isBlockAlgMat_add)
open RationalBlockTriangular (subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A C E uAlg u v h i W : PTm n}

def residual (A C u v h i : PTm n) :=
  let m := u*h
  let k := v*h
  matMul (matSub (identityMat m) (matMul A C m k m) m m) (matMul A (selector v h i) m k h) m m h

ipra_subst residual [subst_matMul,subst_matSub,subst_identityMat,subst_selector]

theorem residual_field (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v u h C)
    (hi : Γ ⊢[PRAAx] lt i v) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u one h (residual A C u v h i) := by
  have d := isBlockAlgMat_sub (isBlockAlgMat_id E uAlg u h hAlg) (isBlockAlgMat_matMul hAlg ha hc)
  have x := isBlockAlgMat_matMul hAlg ha (col_in_field hAlg hi)
  have z := isBlockAlgMat_matMul hAlg d x
  ipra_rw [one_mul h] at z using [subst_isBlockAlgMat,subst_matMul]
  exact z

theorem extend_field (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v u h C)
    (hi : Γ ⊢[PRAAx] lt i v)
    (hw : Γ ⊢[PRAAx] isBlockAlgMat E uAlg one u h W) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v u h (extend A C (selector v h i) W (u*h) (v*h) h) := by
  have d := isBlockAlgMat_sub (isBlockAlgMat_id E uAlg u h hAlg) (isBlockAlgMat_matMul hAlg ha hc)
  have j := col_in_field hAlg hi
  have diff := isBlockAlgMat_sub j (isBlockAlgMat_matMul hAlg hc (isBlockAlgMat_matMul hAlg ha j))
  have upd := isBlockAlgMat_add hc (isBlockAlgMat_matMul hAlg diff (isBlockAlgMat_matMul hAlg hw d))
  ipra_rw [one_mul h] at upd using [subst_isBlockAlgMat,subst_matAdd,subst_matMul,subst_matSub]
  exact upd

#print axioms residual_field
#print axioms extend_field

end LeanProofs.IPRA.Analysis.RationalBlockRank
