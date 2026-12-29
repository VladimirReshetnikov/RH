import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Compressing a common ambient action

The composite of an inclusion and a projection intertwines the
induced actions. On columns fixed by the other ambient projection,
the reverse composite recovers the original columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (matEq matMul identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S T C D H A B X l d : PTm n}

theorem compression_link
    (ac : Γ ⊢[PRAAx] matEq (matMul A C d d l) (matMul C H d l l) d l)
    (ht : Γ ⊢[PRAAx] matEq (matMul H T l l d) (matMul T B l d d) l d) :
    let E := matMul C T d l d
    Γ ⊢[PRAAx] matEq (matMul A E d d d) (matMul E B d d d) d d := by
  dsimp only
  ipra_mat_mul [ac,ht]

theorem compression_inverse
    (dt : Γ ⊢[PRAAx] matEq (matMul D T d l d) (identityMat d) d d)
    (fix : Γ ⊢[PRAAx] matEq (matMul S (matMul C (matMul T X l d d) d l d) l d d)
      (matMul T X l d d) l d) :
    Γ ⊢[PRAAx] matEq (matMul (matMul D S d l d) (matMul (matMul C T d l d) X d d d) d d d) X d d := by
  ipra_mat_mul [fix,dt]

theorem compression_fixes
    (ht : Γ ⊢[PRAAx] matEq (matMul H T l l d) (matMul T B l d d) l d)
    (f : Γ ⊢[PRAAx] matEq (matMul B X d d d) X d d) :
    Γ ⊢[PRAAx] matEq (matMul H (matMul T X l d d) l l d) (matMul T X l d d) l d := by
  ipra_mat_mul [ht,f]

#print axioms compression_link
#print axioms compression_inverse
#print axioms compression_fixes

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
