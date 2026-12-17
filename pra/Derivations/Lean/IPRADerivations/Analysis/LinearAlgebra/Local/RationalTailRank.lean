import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedProjection

/-! # A kernel with prescribed final coordinates bounds the image rank

If every final coordinate can be lifted into the kernel, all columns
are combinations of the initial ones. The factorization uses the
negative of the initial coordinates of the lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockTriangular (matNeg zeroMat matMul_hcat_vcat matAdd_comm matAdd_congr_matEq matEq_hcatMat)
open RationalLocalDefect (matEq_hcat_subMat matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P U b m j k : PTm n}

theorem factor_of_kernel_tail
    (ker : Γ ⊢[PRAAx] matEq (matMul P (vcatMat U (identityMat k) j k k) b (j+k) k)
      (zeroMat b k) b k) :
    Γ ⊢[PRAAx] matEq (matMul (subMat P zero zero b j)
      (hcatMat (identityMat j) (matNeg U j k) j j k) b j (j+k)) P b (j+k) := by
  let A := subMat P zero zero b j
  let B := subMat P zero j b k
  have split := matEq_hcat_subMat (Γ := Γ) P b j k
  have eq := matEq_trans (matMul_congr_left _ b (j+k) k split)
    (matEq_trans (matMul_hcat_vcat A B U (identityMat k) b j k k)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ b k) (matMul_id_right B b k))
        (matAdd_comm _ _ b k)))
  have tail := matEq_eq_matNeg_of_matAdd_zero (matEq_trans (matEq_symm eq) ker)
  exact matEq_trans (matMul_hcat_right A _ _ b j j k)
    (matEq_trans (matEq_hcatMat (matMul_id_right A b j)
      (matEq_trans (matMul_neg_right A U b j k) (matEq_symm tail))) (matEq_symm split))

theorem rank_of_kernel_tail (dim : Γ ⊢[PRAAx] m ≐ j+k)
    (ker : Γ ⊢[PRAAx] matEq (matMul P (vcatMat U (identityMat k) j k k) b m k)
      (zeroMat b k) b k) :
    Γ ⊢[PRAAx] le (rank P b m) j := by
  ipra_rw [dim] at ker using [subst_matEq,subst_matMul]
  ipra_rw [dim] using [subst_rank]
  exact rank_le (factor_of_kernel_tail ker)

#print axioms factor_of_kernel_tail
#print axioms rank_of_kernel_tail

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
