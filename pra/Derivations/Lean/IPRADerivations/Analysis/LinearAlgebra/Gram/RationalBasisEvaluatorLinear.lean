import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorVector

/-! # Linearity of evaluation in the last tensor factor -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq subst_matAdd zeroMat subst_zeroMat matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron matKron_congr_matEq matKron_add_right matKron_sub_right
  matKron_scale_right subst_matKron)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_self)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_congr_matEq regRep_zero regRep_add
  regRep_scale regRep_stdCol stdCol blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h z w j : PTm n}

def evaluates (E u h z : PTm n) :=
  matEq (matMul (evaluator E u h) (inject (u*h) h z) (u*h) ((u*h)*h) (u*h))
    (blockMetric (regRep E h z) u h) (u*h) (u*h)

ipra_subst evaluates [subst_matEq,subst_matMul,subst_evaluator,subst_inject,subst_regRep,subst_blockMetric]

private theorem width (m : PTm n) : Γ ⊢[PRAAx] m*one ≐ m := by ipra_ring

private theorem inject_congr (m : PTm n) (eq : Γ ⊢[PRAAx] matEq z w h one) :
    Γ ⊢[PRAAx] matEq (inject m h z) (inject m h w) (m*h) m := by
  have e := matKron_congr_matEq (matEq_refl (identityMat m) m m) eq
  ipra_rw [width m] at e using [subst_matEq,subst_matKron]
  exact e

theorem evaluates_congr (eq : Γ ⊢[PRAAx] matEq z w h one) (hZ : Γ ⊢[PRAAx] evaluates E u h z) :
    Γ ⊢[PRAAx] evaluates E u h w :=
  matEq_trans (matMul_congr_right _ (u*h) ((u*h)*h) (u*h) (inject_congr _ (matEq_symm eq)))
    (matEq_trans hZ (matKron_congr_matEq (matEq_refl _ u u) (regRep_congr_matEq eq)))

private theorem tensor_zero (A m k r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (zeroMat r s) m k r s) (zeroMat (m*r) (k*s)) (m*r) (k*s) := by
  let Z := zeroMat r s
  refine matEq_trans (matKron_congr_matEq (matEq_refl _ m k) (matEq_symm (matSub_self Z r s))) ?_
  exact matEq_trans (matKron_sub_right A Z Z m k r s) (matSub_self _ _ _)

theorem evaluates_zero (E u h : PTm n) : Γ ⊢[PRAAx] evaluates E u h (zeroMat h one) := by
  let m := u*h
  have zero := tensor_zero (Γ := Γ) (identityMat m) m m h one
  ipra_rw [width m] at zero using [subst_matEq,subst_matKron,subst_zeroMat]
  have rhs := matEq_trans (matKron_congr_matEq (matEq_refl (Γ := Γ) (identityMat u) u u) (regRep_zero E h))
    (tensor_zero _ _ _ _ _)
  exact matEq_trans (matMul_congr_right _ m (m*h) m zero)
    (matEq_trans (matMul_zero_right m (m*h) m _) (matEq_symm rhs))

theorem evaluates_basis (E u : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] evaluates E u h (stdCol h j) :=
  matEq_trans (evaluator_pick E u hj)
    (matEq_symm (matKron_congr_matEq (matEq_refl _ u u) (regRep_stdCol E h j hj)))

theorem evaluates_scale (c : PTm n) (hz : Γ ⊢[PRAAx] evaluates E u h z) :
    Γ ⊢[PRAAx] evaluates E u h (scaleMat c z h one) := by
  let m := u*h
  have scale := matKron_scale_right (Γ := Γ) c (identityMat m) z m m h one
  ipra_rw [width m] at scale using [subst_matEq,subst_matKron,subst_scaleMat]
  have rhs := matEq_trans (matKron_congr_matEq (matEq_refl (Γ := Γ) (identityMat u) u u)
    (regRep_scale c E h z)) (matKron_scale_right c _ _ u u h h)
  refine matEq_trans (matMul_congr_right _ m (m*h) m scale) (matEq_trans (scaleMat_mul_left c _ _ m (m*h) m) ?_)
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hz) (matEq_symm rhs)

theorem evaluates_add (hz : Γ ⊢[PRAAx] evaluates E u h z) (hw : Γ ⊢[PRAAx] evaluates E u h w) :
    Γ ⊢[PRAAx] evaluates E u h (matAdd z w h one) := by
  let m := u*h
  have add := matKron_add_right (Γ := Γ) (identityMat m) z w m m h one
  ipra_rw [width m] at add using [subst_matEq,subst_matKron,subst_matAdd]
  have rhs := matEq_trans (matKron_congr_matEq (matEq_refl (Γ := Γ) (identityMat u) u u)
    (regRep_add E h z w)) (matKron_add_right _ _ _ u u h h)
  refine matEq_trans (matMul_congr_right _ m (m*h) m add) (matEq_trans (matMul_add_right _ _ _ m (m*h) m) ?_)
  exact matEq_trans (matAdd_congr_matEq hz hw) (matEq_symm rhs)

#print axioms evaluates_zero
#print axioms evaluates_scale
#print axioms evaluates_add

end LeanProofs.IPRA.Analysis.RationalSplitColumn
