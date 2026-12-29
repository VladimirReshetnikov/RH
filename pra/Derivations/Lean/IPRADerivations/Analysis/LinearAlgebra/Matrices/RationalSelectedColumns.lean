import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFixed

/-! # Fixed columns are closed under scaling and right composition

The selected matrices act on the left, so both operations keep
their common fixed space. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16600

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra


open RationalMatrixAlgebra
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t A : PTm 2} {N d z y j W V : PTm n}

theorem selectedFixed.scale (b : PTm n) (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W) :
    Γ ⊢[PRAAx] selectedFixed t A N d z y j (scaleMat b W d d) := by
  unfold selectedFixed
  ipra_enter [hi,hit] with [h] using [subst_selectedFixed,subst_inst2,subst_matEq,
    subst_matMul,subst_scaleMat]
  exact matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (selectedFixed.atIndex h hi hit))

theorem selectedFixed.compose (V : PTm n) (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W) :
    Γ ⊢[PRAAx] selectedFixed t A N d z y j (matMul W V d d d) := by
  unfold selectedFixed
  ipra_enter [hi,hit] with [h] using [subst_selectedFixed,subst_inst2,subst_matEq,subst_matMul]
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left _ _ _ _ (selectedFixed.atIndex h hi hit))

theorem selectedFixed.congr (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W)
    (e : Γ ⊢[PRAAx] matEq W V d d) :
    Γ ⊢[PRAAx] selectedFixed t A N d z y j V := by
  unfold selectedFixed
  ipra_enter [hi,hit] with [h,e] using [subst_selectedFixed,subst_inst2,subst_matEq,subst_matMul]
  exact matEq_trans (matEq_symm (matMul_congr_right _ _ _ _ e))
    (matEq_trans (selectedFixed.atIndex h hi hit) e)

#print axioms selectedFixed.scale
#print axioms selectedFixed.compose
#print axioms selectedFixed.congr

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
