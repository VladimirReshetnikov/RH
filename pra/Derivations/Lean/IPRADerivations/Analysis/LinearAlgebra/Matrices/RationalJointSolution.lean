import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # A common solution of two rectangular matrix equations

For A D = W and D B = Y the separate image and row tests are
necessary. Together with W B = A Y they are sufficient. Start
with the solution to the first equation and add a correction
in the kernel of A to enforce the second. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 21400

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matMul_zero_left matAdd_congr_matEq matAdd_zero_left)
open RationalMatrixDistributivity (matMul_add_right matMul_add_left)
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_congr_matEq matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B W Y D m k t r : PTm n}

def twoSidedTest (A B W Y m k t r : PTm n) :=
  inImage A W m k t ⋏ inRows B Y t r k ⋏
    matEq (matMul W B m t r) (matMul A Y m k r) m r

def jointSolution (A B W Y m k t r : PTm n) :=
  matAdd (matMul (kernel A m k) (correction Y B k t r) k k t)
    (coordinates A W m k t) k t

ipra_subst twoSidedTest [subst_inImage,subst_inRows,subst_matEq,subst_matMul]
ipra_subst jointSolution [subst_matAdd,subst_matMul,subst_kernel,subst_correction,subst_coordinates]

theorem twoSidedTest.of_solution
    (l : Γ ⊢[PRAAx] matEq W (matMul A D m k t) m t)
    (s : Γ ⊢[PRAAx] matEq Y (matMul D B k t r) k r) :
    Γ ⊢[PRAAx] twoSidedTest A B W Y m k t r :=
  .andI (of_factor l) (.andI (rows_of_factor s) (by ipra_mat_mul [l,s]))

theorem twoSidedTest.left (h : Γ ⊢[PRAAx] inImage A W m k t) (B Y r : PTm n) :
    Γ ⊢[PRAAx] matEq W (matMul A (jointSolution A B W Y m k t r) m k t) m t := by
  let C := correction Y B k t r
  have z := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) A (kernel A m k) C m k k t))
    (matEq_trans (matMul_congr_left C m k t (kernel_zero A m k)) (matMul_zero_left m k t C))
  exact ipra_chain matEq_trans [h,matEq_symm (matAdd_zero_left _ _ _),
    matEq_symm (matAdd_congr_matEq z (matEq_refl _ _ _)),matEq_symm (matMul_add_right _ _ _ _ _ _)]

theorem twoSidedTest.right (h : Γ ⊢[PRAAx] twoSidedTest A B W Y m k t r) :
    Γ ⊢[PRAAx] matEq Y (matMul (jointSolution A B W Y m k t r) B k t r) k r := by
  ipra_obtain ⟨_,rows,compat⟩ := h
  let G := inverse A m k
  have main : Γ ⊢[PRAAx] matEq (matMul (coordinates A W m k t) B k t r)
      (matMul (matMul G A k m k) Y k k r) k r := by
    unfold coordinates
    dsimp only [G]
    ipra_mat_mul [compat]
  have rest := matEq_trans (matMul_assoc (Γ := Γ) (kernel A m k) (correction Y B k t r) B k k t r)
    (matMul_congr_right (kernel A m k) k k r (matEq_symm rows))
  have sub := matEq_trans (matMul_sub_left (Γ := Γ) (identityMat k) (matMul G A k m k) Y k k r)
    (matSub_congr_matEq (matMul_id_left Y k r) (matEq_refl _ _ _))
  exact matEq_symm (ipra_chain matEq_trans [matMul_add_left _ _ _ _ _ _,
    matAdd_congr_matEq (matEq_trans rest sub) main,matAdd_sub_cancel _ _ _ _])

theorem twoSidedTest.solve (h : Γ ⊢[PRAAx] twoSidedTest A B W Y m k t r) :
    let D := jointSolution A B W Y m k t r
    Γ ⊢[PRAAx] matEq W (matMul A D m k t) m t ⋏ matEq Y (matMul D B k t r) k r :=
  .andI (twoSidedTest.left h.andE₁ B Y r) (twoSidedTest.right h)

#print axioms twoSidedTest.of_solution
#print axioms twoSidedTest.left
#print axioms twoSidedTest.right
#print axioms twoSidedTest.solve

end LeanProofs.IPRA.Analysis.RationalInnerInverse
