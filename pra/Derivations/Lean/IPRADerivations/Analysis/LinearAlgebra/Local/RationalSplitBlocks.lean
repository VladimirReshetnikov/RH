import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Assembling the inverse equations for a direct sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitBlocks

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (matMul_vcat_hcat_blocks matEq_blocks identity_blocks)
open RationalBlockTriangular (zeroMat matAdd matMul_hcat_vcat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B K H p q m : PTm n}

theorem left
    (ak : Γ ⊢[PRAAx] matEq (matMul A K p m p) (identityMat p) p p)
    (ah : Γ ⊢[PRAAx] matEq (matMul A H p m q) (zeroMat p q) p q)
    (bk : Γ ⊢[PRAAx] matEq (matMul B K q m p) (zeroMat q p) q p)
    (bh : Γ ⊢[PRAAx] matEq (matMul B H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat A B p q m) (hcatMat K H m p q) (p+q) m (p+q))
      (identityMat (p+q)) (p+q) (p+q) :=
  ipra_chain matEq_trans [matMul_vcat_hcat_blocks A B K H p q m p q,
    matEq_blocks ak ah bk bh, matEq_symm (identity_blocks p q)]

theorem right
    (sum : Γ ⊢[PRAAx] matEq (matAdd (matMul K A m p m) (matMul H B m q m) m m)
      (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat K H m p q) (vcatMat A B p q m) m (p+q) m)
      (identityMat m) m m :=
  matEq_trans (matMul_hcat_vcat K H A B m p q m) sum

#print axioms left
#print axioms right

end LeanProofs.IPRA.Analysis.RationalSplitBlocks
