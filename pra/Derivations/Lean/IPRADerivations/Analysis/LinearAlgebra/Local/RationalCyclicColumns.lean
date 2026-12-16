import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Project the first and remaining columns of a basis change

The first column contributes one generator. The trailing columns
project to the same square block used for a congruence kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalCyclicLift

open_ipra
open RationalBlockMatrices (vcatMat hcatMat subMat subst_subMat)
open RationalBlockPartitions (upper top subst_upper)
open RationalBlockTriangular (zeroMat matAdd matEq_hcatMat matMul_hcat_vcat)
open RationalIntegralBlocks (integerRect integer_zero integer_identity integer_hcat integer_mul)
open RationalKernelTail (S integer_submatrix split_rows)
open RationalLocalDefect (matEq_hcat_subMat matEq_vcat_subMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generator (F p : PTm n) :=
  matMul (upper p one) (subMat F zero zero (p+one) one) p (p+one) one

ipra_subst generator [subst_matMul,subst_subMat,subst_upper]

theorem integer_generator {F p : PTm n} (h : Γ ⊢[PRAAx] integerRect F (p+one) (p+one)) :
    Γ ⊢[PRAAx] integerRect (generator F p) p one := by
  refine integer_mul (integer_hcat (integer_identity p) (integer_zero p one))
    (integer_submatrix ?_ ?_ h)
  · exact le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)
  exact le_congr (zero_add _).eqSymm (.eqRefl _) (le_add_left one p)

theorem project_columns (F p : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (upper p one) F p (p+one) (one+p))
      (hcatMat (generator F p) (S (RationalKernelTail.D F p) p) p one p) p (one+p) := by
  refine matEq_trans (matMul_congr_right _ p (p+one) (one+p) (matEq_hcat_subMat F (p+one) one p))
    (matEq_trans (matMul_hcat_right _ _ _ p (p+one) one p) (matEq_hcatMat (matEq_refl _ p one) ?_))
  exact matEq_trans (matMul_congr_right _ p (p+one) p (split_rows (RationalKernelTail.D F p) p)) (top _ _ p one p)

private theorem resize {d e : PTm n} (A B m k : PTm n) (eq : Γ ⊢[PRAAx] d ≐ e) :
    Γ ⊢[PRAAx] matEq (matMul A B m d k) (matMul A B m e k) m k := by
  ipra_rw [eq] using [subst_matEq,subst_matMul]
  exact matEq_refl _ _ _

theorem project_product {X F Y p : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul F Y (p+one) (p+one) one)
      (vcatMat X (zeroMat one one) p one one) (p+one) one) :
    Γ ⊢[PRAAx] matEq X
      (matAdd (matMul (generator F p) (subMat Y zero zero one one) p one one)
        (matMul (S (RationalKernelTail.D F p) p) (subMat Y one zero p one) p p one) p one) p one := by
  have proj := matEq_trans (matMul_congr_right (upper p one) p (p+one) one h)
    (top X _ p one one)
  refine matEq_trans (matEq_symm proj) ?_
  have w := add_comm (Γ := Γ) p one
  refine matEq_trans (matMul_congr_right _ p (p+one) one (resize F Y (p+one) one w))
    (matEq_trans (matEq_symm (matMul_assoc _ F Y p (p+one) (one+p) one)) ?_)
  exact matEq_trans (matMul_congr_left Y p (one+p) one (project_columns F p))
    (matEq_trans (matMul_congr_right _ p (one+p) one (matEq_vcat_subMat Y one p one))
      (matMul_hcat_vcat _ _ _ _ p one p one))

#print axioms integer_generator
#print axioms project_product

end LeanProofs.IPRA.Analysis.RationalCyclicLift
