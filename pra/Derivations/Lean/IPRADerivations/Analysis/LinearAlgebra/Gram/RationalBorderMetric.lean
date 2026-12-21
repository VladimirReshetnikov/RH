import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # Rectangular pairings for a block diagonal metric -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockMatrices (blockDiagMat vcatMat hcatMat)
open RationalBlockTriangular (matAdd matEq_blockDiagMat matMul_hcat_vcat transpose_hcatMat matMul_vcat_left
  transpose_vcatMat transpose_blockDiagMat)
open RationalLocalLattice (matMul_hcat_blockDiag)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairRows (J X b m : PTm n) := matMul (transpose X b m) J m b b

theorem pair_rows (J X Y b k p : PTm n) :
    Γ ⊢[PRAAx] matEq (pairRows J (hcatMat X Y b k p) b (k+p))
      (vcatMat (pairRows J X b k) (pairRows J Y b p) k p b) (k+p) b :=
  matEq_trans (matMul_congr_left J _ _ _ (transpose_hcatMat X Y b k p))
    (matMul_vcat_left _ _ J k p b b)

/-- The p by q matrix of pairings between the columns of X and Y. -/
def cross (H X Y b p q : PTm n) := matMul (matMul (transpose X b p) H p b b) Y p b q

ipra_subst cross [subst_matMul,subst_transpose]

theorem cross_vcat (J C X R Y S b q p m : PTm n) :
    Γ ⊢[PRAAx] matEq (cross (blockDiagMat J C b q) (vcatMat X R b q p)
      (vcatMat Y S b q m) (b+q) p m)
      (matAdd (cross J X Y b p m) (cross C R S q p m) p m) p m := by
  have split := matEq_trans (matMul_congr_left (blockDiagMat J C b q) p (b+q) (b+q)
    (transpose_vcatMat (Γ := Γ) X R b q p))
    (matMul_hcat_blockDiag (transpose X b p) (transpose R q p) J C p b q)
  exact matEq_trans (matMul_congr_left (vcatMat Y S b q m) p (b+q) m split)
    (matMul_hcat_vcat _ _ Y S p b q m)

theorem symmetric_block (J C b q : PTm n)
    (sj : Γ ⊢[PRAAx] symmetric J b) (sc : Γ ⊢[PRAAx] symmetric C q) :
    Γ ⊢[PRAAx] symmetric (blockDiagMat J C b q) (b+q) :=
  symmetric_of_matEq_transpose (matEq_trans (transpose_blockDiagMat J C b q)
    (matEq_blockDiagMat (symmetric_to_matEq_transpose sj) (symmetric_to_matEq_transpose sc)))

#print axioms cross_vcat
#print axioms symmetric_block

end LeanProofs.IPRA.Analysis.RationalBorderMetric
