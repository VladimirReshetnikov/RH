import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarBasisTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorLinear

/-! # Linearity in the scalar argument for an arbitrary action matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat matMul_zero_right)
open RationalKroneckerProduct (matKron_add_right matKron_scale_right subst_matKron)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left subst_scaleMat)
open RationalMatrixAlgebra
open private inject_congr tensor_zero width from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorLinear

variable {n : ℕ} {Γ : List (Fm PTm n)} {h z w : PTm n}

theorem scalarAt_congr (K u : PTm n) (eq : Γ ⊢[PRAAx] matEq z w h one) :
    Γ ⊢[PRAAx] matEq (scalarAt K u h z) (scalarAt K u h w) u u :=
  matMul_congr_right K u (u*h) u (inject_congr u eq)

theorem scalarAt_zero (K u h : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarAt K u h (zeroMat h one)) (zeroMat u u) u u := by
  have e := tensor_zero (Γ := Γ) (identityMat u) u u h one
  ipra_rw [width u] at e using [subst_matEq,subst_matKron,subst_zeroMat]
  exact matEq_trans (matMul_congr_right K u (u*h) u e) (matMul_zero_right u (u*h) u K)

theorem scalarAt_add (K u h z w : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarAt K u h (matAdd z w h one))
      (matAdd (scalarAt K u h z) (scalarAt K u h w) u u) u u := by
  have e := matKron_add_right (Γ := Γ) (identityMat u) z w u u h one
  ipra_rw [width u] at e using [subst_matEq,subst_matKron,subst_matAdd]
  exact matEq_trans (matMul_congr_right K u (u*h) u e) (matMul_add_right K _ _ u (u*h) u)

theorem scalarAt_scale (K u h c z : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarAt K u h (scaleMat c z h one))
      (scaleMat c (scalarAt K u h z) u u) u u := by
  have e := matKron_scale_right (Γ := Γ) c (identityMat u) z u u h one
  ipra_rw [width u] at e using [subst_matEq,subst_matKron,subst_scaleMat]
  exact matEq_trans (matMul_congr_right K u (u*h) u e) (scaleMat_mul_left c K _ u (u*h) u)

#print axioms scalarAt_congr
#print axioms scalarAt_zero
#print axioms scalarAt_add
#print axioms scalarAt_scale

end LeanProofs.IPRA.Analysis.RationalSplitColumn
