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
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one scaleMat_mul_left scaleMat_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)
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
  apply cancel_scale hs
  have uu := matEq_symm (matEq_trans (scale_succ _ _ _ _) hx)
  have uh := matEq_trans (matEq_symm (scaleMat_mul_left (Γ := Γ) (natCode s)
    (transpose U d m) H m d m)) (matMul_congr_right (transpose U d m) m d m hh)
  ipra_mat_expr [transpose_congr_matEq hh, uh, uu]

theorem row_lower
    (hu : Γ ⊢[PRAAx] matEq (matMul U (transpose U d m) d m d)
      (scaleMat (natCode s) (identityMat d) d d) d d)
    (hh : Γ ⊢[PRAAx] matEq (scaleMat (natCode s) H d m) (matAdd X U d m) d m) :
    Γ ⊢[PRAAx] matEq (matMul U (lower U H d m) d m m) (matNeg X d m) d m := by
  unfold lower
  ipra_mat_expr [hu, hh]

theorem lower_gram
    (row : Γ ⊢[PRAAx] matEq (matMul U (lower U H d m) d m m) (matNeg X d m) d m) :
    let Y := lower U H d m
    Γ ⊢[PRAAx] matEq (matMul (transpose Y m m) Y m m m)
      (matAdd Y (matMul (transpose H d m) X m d m) m m) m m := by
  intro Y
  have t : Γ ⊢[PRAAx] matEq (transpose Y m m)
      (matSub (identityMat m) (matMul (transpose H d m) U m d m) m m) m m := by
    dsimp only [Y, lower]
    ipra_mat_expr
  refine matEq_trans (matMul_congr_left Y m m m t) ?_
  ipra_mat_expr [row]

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
