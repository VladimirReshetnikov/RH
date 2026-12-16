import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Assembling the inverse equations for a direct sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitBlocks

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (zeroMat matAdd matMul_hcat_vcat matMul_vcat_left matEq_hcatMat matEq_vcatMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B K H p q m : PTm n}

theorem left
    (ak : Γ ⊢[PRAAx] matEq (matMul A K p m p) (identityMat p) p p)
    (ah : Γ ⊢[PRAAx] matEq (matMul A H p m q) (zeroMat p q) p q)
    (bk : Γ ⊢[PRAAx] matEq (matMul B K q m p) (zeroMat q p) q p)
    (bh : Γ ⊢[PRAAx] matEq (matMul B H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat A B p q m) (hcatMat K H m p q) (p+q) m (p+q))
      (identityMat (p+q)) (p+q) (p+q) := by
  have top := matEq_trans (matMul_hcat_right A K H p m p q) (matEq_hcatMat ak ah)
  have bot := matEq_trans (matMul_hcat_right B K H q m p q) (matEq_hcatMat bk bh)
  have id := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) p q) (block_rows _ _ p q)
  exact matEq_trans (matMul_vcat_left A B _ p q m (p+q))
    (matEq_trans (matEq_vcatMat top bot) (matEq_symm id))

theorem right
    (sum : Γ ⊢[PRAAx] matEq (matAdd (matMul K A m p m) (matMul H B m q m) m m)
      (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat K H m p q) (vcatMat A B p q m) m (p+q) m)
      (identityMat m) m m :=
  matEq_trans (matMul_hcat_vcat K H A B m p q m) sum

#print axioms left
#print axioms right

end LeanProofs.IPRA.Analysis.RationalSplitBlocks
