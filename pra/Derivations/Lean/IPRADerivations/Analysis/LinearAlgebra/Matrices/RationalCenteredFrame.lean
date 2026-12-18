import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceSymmetry

/-! # An orthonormal frame for a kernel by a rectangular correction

Write U for a d by m block row with UUᵀ = sI and X for a d by m matrix
with (s+1)XᵀX = UᵀU. Set H = (X+U)/s. The columns of the stack of X and
I−UᵀH are orthonormal and lie in the kernel of [I U]. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (vcatMat subst_vcatMat hcatMat)
open RationalBlockTriangular
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq rationalEq_refl
  multiply_reciprocal_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_right scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq matAdd_sub_cancel transpose_matSub transpose_matAdd transpose_scaleMat)
open RationalMatrixValuation (sub_of_sum)
open RationalNaturalScaling (scale_succ divide_scale nat_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U X H d m s : PTm n}

def correction (U X d m s : PTm n) :=
  scaleMat (reciprocal (natCode s)) (matAdd X U d m) d m

def lower (U H d m : PTm n) := matSub (identityMat m) (matMul (transpose U d m) H m d m) m m

def frame (U X d m s : PTm n) := vcatMat X (lower U (correction U X d m s) d m) d m m

ipra_subst correction [subst_scaleMat,subst_reciprocal,subst_natCode,subst_matAdd]
ipra_subst lower [subst_matSub,subst_identityMat,subst_matMul,subst_transpose]
ipra_subst frame [subst_vcatMat,subst_lower,subst_correction]

theorem scale_divide (A d m : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode s) (scaleMat (reciprocal (natCode s)) A d m) d m) A d m :=
  matEq_trans (scaleMat_scaleMat _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_right _ (nat_nonzero s hs)))
      (matEq_refl _ _ _)) (scaleMat_one A d m))

theorem cancel_scale {A B : PTm n} (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] matEq (scaleMat (natCode s) A d m) (scaleMat (natCode s) B d m) d m) :
    Γ ⊢[PRAAx] matEq A B d m :=
  matEq_trans (matEq_symm (divide_scale s A d m hs)) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) h) (divide_scale s B d m hs))

theorem balance (hs : Γ ⊢[PRAAx] le one s)
    (hh : Γ ⊢[PRAAx] matEq (scaleMat (natCode s) H d m) (matAdd X U d m) d m)
    (hx : Γ ⊢[PRAAx] matEq (scaleMat (natCode (succ s))
      (matMul (transpose X d m) X m d m) m m) (matMul (transpose U d m) U m d m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (transpose H d m) X m d m)
      (matMul (transpose X d m) X m d m) m m) (matMul (transpose U d m) H m d m) m m := by
  have t := matEq_trans (matEq_symm (transpose_scaleMat (Γ := Γ) (natCode s) H d m))
    (matEq_trans (transpose_congr_matEq hh) (transpose_matAdd X U d m))
  have h₁ := matEq_trans (matEq_symm (scaleMat_mul_right (Γ := Γ) (natCode s)
    (transpose H d m) X m d m)) (matEq_trans (matMul_congr_left X m d m t)
      (matMul_add_left _ _ _ _ _ _))
  have h₂ := matEq_trans (matEq_symm (scaleMat_mul_left (Γ := Γ) (natCode s)
    (transpose U d m) H m d m)) (matEq_trans (matMul_congr_right _ _ _ _ hh)
      (matMul_add_right _ _ _ _ _ _))
  apply cancel_scale hs
  refine matEq_trans (scaleMat_add _ _ _ _ _) (matEq_trans (matAdd_comm _ _ _ _) ?_)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) h₁) ?_
  refine matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_trans (scale_succ _ _ _ _) hx) (matEq_refl _ _ _))
    (matEq_trans (matAdd_comm _ _ _ _) (matEq_symm h₂))

theorem row_lower
    (hu : Γ ⊢[PRAAx] matEq (matMul U (transpose U d m) d m d)
      (scaleMat (natCode s) (identityMat d) d d) d d)
    (hh : Γ ⊢[PRAAx] matEq (scaleMat (natCode s) H d m) (matAdd X U d m) d m) :
    Γ ⊢[PRAAx] matEq (matMul U (lower U H d m) d m m) (matNeg X d m) d m := by
  have h := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) U (transpose U d m) H d m d m))
    (matEq_trans (matMul_congr_left H d d m hu) (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _)) hh)))
  refine matEq_trans (matMul_sub_right _ _ _ _ _ _) (matEq_trans
    (matSub_congr_matEq (matMul_id_right _ _ _) h) (sub_of_sum ?_))
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _))
    (matEq_trans (matAdd_congr_matEq (matEq_trans (matAdd_comm _ _ _ _) (matAdd_neg_cancel _ _ _))
      (matEq_refl _ _ _)) (matAdd_zero_left _ _ _))

private theorem sub_negative {A B r k : PTm n} :
    Γ ⊢[PRAAx] matEq (matSub A (matNeg B r k) r k) (matAdd A B r k) r k :=
  sub_of_sum (matEq_trans (matAdd_assoc _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_neg_cancel _ _ _))
      (matAdd_zero_right _ _ _)))

theorem lower_gram
    (row : Γ ⊢[PRAAx] matEq (matMul U (lower U H d m) d m m) (matNeg X d m) d m) :
    let Y := lower U H d m
    Γ ⊢[PRAAx] matEq (matMul (transpose Y m m) Y m m m)
      (matAdd Y (matMul (transpose H d m) X m d m) m m) m m := by
  intro Y
  have t := matEq_trans (transpose_matMul (Γ := Γ) (transpose U d m) H m d m)
    (matMul_congr_right _ _ _ _ (transpose_transpose _ _ _))
  have e := matEq_trans (transpose_matSub (Γ := Γ) (identityMat m) _ m m)
    (matSub_congr_matEq (transpose_identityMat m) t)
  have h := matEq_trans (matMul_assoc (Γ := Γ) (transpose H d m) U Y m d m m)
    (matEq_trans (matMul_congr_right _ _ _ _ row) (matMul_neg_right _ _ _ _ _))
  exact matEq_trans (matMul_congr_left Y m m m e) (matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matMul_id_left _ _ _) h) sub_negative))

theorem centered_gram (hs : Γ ⊢[PRAAx] le one s)
    (hu : Γ ⊢[PRAAx] matEq (matMul U (transpose U d m) d m d)
      (scaleMat (natCode s) (identityMat d) d d) d d)
    (hx : Γ ⊢[PRAAx] matEq (scaleMat (natCode (succ s))
      (matMul (transpose X d m) X m d m) m m) (matMul (transpose U d m) U m d m) m m) :
    let F := frame U X d m s
    Γ ⊢[PRAAx] matEq (matMul (hcatMat (identityMat d) U d d m) F d (d+m) m)
      (zeroMat d m) d m ⋏
      matEq (matMul (transpose F (d+m) m) F m (d+m) m) (identityMat m) m m := by
  intro F
  let H := correction U X d m s
  let Y := lower U H d m
  have hh : Γ ⊢[PRAAx] matEq (scaleMat (natCode s) H d m) (matAdd X U d m) d m :=
    scale_divide _ _ _ hs
  have row := row_lower hu hh
  refine .andI (matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matMul_id_left _ _ _) row) (matAdd_neg_cancel _ _ _))) ?_
  refine matEq_trans (matMul_congr_left F m (d+m) m (transpose_vcatMat X Y d m m)) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _) (matEq_trans (matAdd_comm _ _ _ _) ?_)
  refine matEq_trans (matAdd_congr_matEq (lower_gram row) (matEq_refl _ _ _)) ?_
  exact matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (balance hs hh hx)) (matAdd_sub_cancel _ _ _ _))

#print axioms balance
#print axioms row_lower
#print axioms centered_gram

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
