import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarCompose

/-! # Rectangular intertwiners for coordinate actions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalKroneckerProduct (matKron matKron_add_left matKron_scale_left)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left)
open RationalLocalInversion (scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)

variable {K L T X Y u v w h : PTm n}

def respectsRect (K L X u v h : PTm n) :=
  matEq (matMul X L u v (v*h)) (extend K X u u v h) u (v*h)

ipra_subst respectsRect [subst_matEq,subst_matMul,subst_extend]

theorem respectsRect_mul (x : Γ ⊢[PRAAx] respectsRect K L X u v h)
    (y : Γ ⊢[PRAAx] respectsRect L T Y v w h) :
    Γ ⊢[PRAAx] respectsRect K T (matMul X Y u v w) u w h :=
  matEq_trans (matMul_assoc X Y T u v w (w*h))
    (matEq_trans (matMul_congr_right X u v (w*h) y) (extend_intertwine Y w x))

theorem respectsRect_congr (x : Γ ⊢[PRAAx] respectsRect K L X u v h)
    (e : Γ ⊢[PRAAx] matEq X Y u v) : Γ ⊢[PRAAx] respectsRect K L Y u v h :=
  matEq_trans (matMul_congr_left L u v (v*h) (matEq_symm e))
    (matEq_trans x (extend_congr K u h e))

theorem respectsRect_add (x : Γ ⊢[PRAAx] respectsRect K L X u v h)
    (y : Γ ⊢[PRAAx] respectsRect K L Y u v h) :
    Γ ⊢[PRAAx] respectsRect K L (matAdd X Y u v) u v h := by
  refine matEq_trans (matMul_add_left X Y L u v (v*h))
    (matEq_trans (matAdd_congr_matEq x y) (matEq_symm ?_))
  exact matEq_trans (matMul_congr_right K u (u*h) (v*h) (matKron_add_left X Y (identityMat h) u v h h))
    (matMul_add_right K _ _ u (u*h) (v*h))

theorem respectsRect_sub (x : Γ ⊢[PRAAx] respectsRect K L X u v h)
    (y : Γ ⊢[PRAAx] respectsRect K L Y u v h) :
    Γ ⊢[PRAAx] respectsRect K L (matSub X Y u v) u v h :=
  matEq_trans (matMul_sub_left X Y L u v (v*h))
    (matEq_trans (matSub_congr_matEq x y) (matEq_symm (extend_sub K X Y u u v h)))

#print axioms respectsRect_mul
#print axioms respectsRect_congr
#print axioms respectsRect_add
#print axioms respectsRect_sub

end LeanProofs.IPRA.Analysis.RationalSplitColumn
