import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerMap

/-! # Level transformations of matrix lifts

A transformation I + M D keeps the representative R of X = R + M A
and changes the correction to A + D X. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left scaleMat_add)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {W U D M q X R A : PTm n}

theorem lift_columns (Z t : PTm n)
    (x : Γ ⊢[PRAAx] matEq X (matAdd R (scaleMat (natCode M) A q q) q q) q q) :
    Γ ⊢[PRAAx] matEq (matMul X Z q q t)
      (matAdd (matMul R Z q q t) (scaleMat (natCode M) (matMul A Z q q t) q t) q t) q t :=
  matEq_trans (matMul_congr_left Z q q t x)
    (matEq_trans (matMul_add_left R _ Z q q t)
      (matAdd_congr_matEq (matEq_refl _ q t) (scaleMat_mul_right _ A Z q q t)))

theorem lift_action (u : Γ ⊢[PRAAx] special W U D M q)
    (x : Γ ⊢[PRAAx] matEq X (matAdd R (scaleMat (natCode M) A q q) q q) q q) :
    Γ ⊢[PRAAx] matEq (matMul U X q q q)
      (matAdd R (scaleMat (natCode M) (matAdd A (matMul D X q q q) q q) q q) q q) q q := by
  refine matEq_trans (lift_columns X q u.andE₂.andE₁)
    (matEq_trans (matAdd_congr_matEq (matEq_trans (matMul_id_left X q q) x) (matEq_refl _ q q)) ?_)
  exact matEq_trans (matAdd_assoc R _ _ q q)
    (matAdd_congr_matEq (matEq_refl R q q) (matEq_symm (scaleMat_add _ A _ q q)))

#print axioms lift_columns
#print axioms lift_action

end LeanProofs.IPRA.Analysis.RationalSplitColumn
