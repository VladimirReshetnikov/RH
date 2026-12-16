import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Multiplying a partitioned row by two block columns -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat matMul_hcat_vcat matMul_vcat_left
  matAdd subst_matAdd zeroMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blocks (A B C D p q r s : PTm n) :=
  vcatMat (hcatMat A B p r s) (hcatMat C D q r s) p q (r+s)

def dot (X Y A C m p q r : PTm n) :=
  matAdd (matMul X A m p r) (matMul Y C m q r) m r

ipra_subst blocks [subst_hcatMat,subst_vcatMat]
ipra_subst dot [subst_matAdd,subst_matMul]

theorem product_row (X Y A B C D m p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat X Y m p q) (blocks A B C D p q r s) m (p+q) (r+s))
      (hcatMat (dot X Y A C m p q r) (dot X Y B D m p q s) m r s) m (r+s) := by
  have split := interchange (Γ := Γ) A B C D p q r s
  exact matEq_trans (matMul_congr_right _ m (p+q) (r+s) (matEq_symm split))
    (matEq_trans (matMul_hcat_right _ _ _ m (p+q) r s)
      (matEq_hcatMat (matMul_hcat_vcat X Y A C m p q r) (matMul_hcat_vcat X Y B D m p q s)))

theorem product_inverse (X Y Z W A B C D p q r s : PTm n)
    (tl : Γ ⊢[PRAAx] matEq (dot X Y A C p r s p) (identityMat p) p p)
    (tr : Γ ⊢[PRAAx] matEq (dot X Y B D p r s q) (zeroMat p q) p q)
    (bl : Γ ⊢[PRAAx] matEq (dot Z W A C q r s p) (zeroMat q p) q p)
    (br : Γ ⊢[PRAAx] matEq (dot Z W B D q r s q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (blocks X Y Z W p q r s) (blocks A B C D r s p q)
      (p+q) (r+s) (p+q)) (identityMat (p+q)) (p+q) (p+q) := by
  have top := matEq_trans (product_row X Y A B C D p r s p q) (matEq_hcatMat tl tr)
  have bot := matEq_trans (product_row Z W A B C D q r s p q) (matEq_hcatMat bl br)
  have id := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) p q) (block_rows _ _ p q)
  exact matEq_trans (matMul_vcat_left _ _ _ p q (r+s) (p+q))
    (matEq_trans (matEq_vcatMat top bot) (matEq_symm id))

#print axioms product_row
#print axioms product_inverse

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
