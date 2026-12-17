import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerInverse

/-! # Solving M = B W + K T over the rationals

The only obstruction is that M must carry the kernel of T into the
image of B. The computed inner inverses give both unknowns when this
test holds. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right matMul_zero_right)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M B T W K d b w t : PTm n}

def coordinates (B A d w b : PTm n) := matMul (inverse B d w) A w d b

def inImage (B A d w b : PTm n) :=
  matEq A (matMul B (coordinates B A d w b) d w b) d b

def correction (M T d t b : PTm n) := matMul M (inverse T t b) d b t

def compatible (M B T d w t b : PTm n) := inImage B (matMul M (kernel T t b) d b b) d w b

ipra_subst coordinates [subst_matMul,subst_inverse]
ipra_subst inImage [subst_matEq,subst_matMul,subst_coordinates]
ipra_subst correction [subst_matMul,subst_inverse]
ipra_subst compatible [subst_inImage,subst_matMul,subst_kernel]

theorem of_factor (eq : Γ ⊢[PRAAx] matEq M (matMul B W d w b) d b) :
    Γ ⊢[PRAAx] inImage B M d w b := by
  let L := inverse B d w
  have proj := matEq_trans (matMul_assoc (Γ := Γ) B L B d w d w) (inner B d w)
  refine matEq_trans eq (matEq_symm ?_)
  exact matEq_trans (matMul_congr_right B d w b (matMul_congr_right L w d b eq))
    (matEq_trans (matEq_symm (matMul_assoc B L _ d w d b))
      (matEq_trans (matEq_symm (matMul_assoc _ B W d d w b))
        (matMul_congr_left W d w b proj)))

theorem necessary
    (sol : Γ ⊢[PRAAx] matEq M (matAdd (matMul B W d w b) (matMul K T d t b) d b) d b) :
    Γ ⊢[PRAAx] compatible M B T d w t b := by
  let R := kernel T t b
  have gone := matEq_trans (matMul_assoc (Γ := Γ) K T R d t b b)
    (matEq_trans (matMul_congr_right K d t b (kernel_zero T t b)) (matMul_zero_right d t b K))
  apply of_factor (W := matMul W R w b b)
  exact matEq_trans (matMul_congr_left R d b b sol)
    (matEq_trans (matMul_add_left _ _ R d b b)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) gone)
        (matEq_trans (matAdd_zero_right _ _ _) (matMul_assoc B W R d w b b))))

theorem restrict_kernel (M T d t b : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul M (kernel T t b) d b b)
      (matSub M (matMul (correction M T d t b) T d t b) d b) d b :=
  matEq_trans (matMul_sub_right M _ _ d b b)
    (matSub_congr_matEq (matMul_id_right M d b) (matEq_symm (matMul_assoc M _ T d b t b)))

theorem solve (ok : Γ ⊢[PRAAx] compatible M B T d w t b) :
    let W := coordinates B (matMul M (kernel T t b) d b b) d w b
    let K := correction M T d t b
    Γ ⊢[PRAAx] matEq M (matAdd (matMul B W d w b) (matMul K T d t b) d b) d b := by
  intro W K
  have first := matEq_trans (matEq_symm (restrict_kernel M T d t b)) ok
  exact matEq_trans (matEq_symm (matAdd_sub_cancel M _ d b))
    (matAdd_congr_matEq first (matEq_refl _ _ _))

/-- Apply one correction on the ambient space before restricting to A. -/
theorem corrected {Q F A j : PTm n}
    (ok : Γ ⊢[PRAAx] compatible (matMul Q A d j b) B (matMul F A t j b) d w t b) :
    let K := correction (matMul Q A d j b) (matMul F A t j b) d t b
    let D := matSub Q (matMul K F d t j) d j
    Γ ⊢[PRAAx] inImage B (matMul D A d j b) d w b := by
  intro K D
  have sub := matEq_trans (matMul_sub_left (Γ := Γ) Q _ A d j b)
    (matSub_congr_matEq (matEq_refl _ _ _) (matMul_assoc K F A d t j b))
  have eq := matEq_trans sub (matEq_symm (restrict_kernel _ _ d t b))
  exact of_factor (matEq_trans eq ok)

#print axioms corrected
#print axioms necessary
#print axioms solve

end LeanProofs.IPRA.Analysis.RationalInnerInverse
