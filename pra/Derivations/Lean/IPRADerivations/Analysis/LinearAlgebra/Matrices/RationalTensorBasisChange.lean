import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSplitting

/-! # Changing between two rational bases of the same regular action

The transition from V to U is (U V⁻¹) ⊗ I. It acts on both the
original operator and its chosen splitting. Composition only needs
a rank hypothesis on the intermediate basis. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matKron isBlockAlgMat_matMul)
open RationalBlockKrylov (split_intertwine)
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse right_inverse_id_right)
open RationalIndependentColumns (right_of_equal_width)
open RationalKroneckerProduct (matKron subst_matKron product_id_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A m h t U V : PTm n}

def tensorBasisChange (U V m h : PTm n) :=
  let d := m*h
  matMul (matKron U (identityMat h) m m h h)
    (matKron (leftInverse V m m) (identityMat h) m m h h) d d d

ipra_subst tensorBasisChange [subst_matMul,subst_matKron,subst_identityMat,subst_leftInverse]

theorem tensorBasisChange_kron (U V m h : PTm n) :
    Γ ⊢[PRAAx] matEq (tensorBasisChange U V m h)
      (matKron (matMul U (leftInverse V m m) m m m) (identityMat h) m m h h) (m*h) (m*h) :=
  product_id_right U (leftInverse V m m) m m m h

theorem tensorBasisChange_block (U V m : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (tensorBasisChange U V m h) := by
  have id := inRegAlg_id E a h alg.andE₁
  exact isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_matKron U _ E a m m h id)
    (isBlockAlgMat_matKron (leftInverse V m m) _ E a m m h id)

theorem tensorBasisChange_self (h : PTm n) (hu : Γ ⊢[PRAAx] fullColumns U m m) :
    Γ ⊢[PRAAx] matEq (tensorBasisChange U U m h) (identityMat (m*h)) (m*h) (m*h) :=
  right_inverse_id_right h (right_of_equal_width (.eqRefl _) (left_inverse _ _ _ hu))

theorem tensorBasisChange_compose (U W h : PTm n) (hv : Γ ⊢[PRAAx] fullColumns V m m) :
    let d := m*h
    Γ ⊢[PRAAx] matEq (matMul (tensorBasisChange U V m h) (tensorBasisChange V W m h) d d d)
      (tensorBasisChange U W m h) d d := by
  dsimp only [tensorBasisChange]
  ipra_mat_mul [right_inverse_id_right h (left_inverse _ _ _ hv)]

theorem tensorBasisChange_inverse (h : PTm n)
    (hu : Γ ⊢[PRAAx] fullColumns U m m) (hv : Γ ⊢[PRAAx] fullColumns V m m) :
    let d := m*h
    let S := tensorBasisChange U V m h
    let T := tensorBasisChange V U m h
    Γ ⊢[PRAAx] matEq (matMul S T d d d) (identityMat d) d d ⋏
      matEq (matMul T S d d d) (identityMat d) d d :=
  .andI (matEq_trans (tensorBasisChange_compose U U h hv) (tensorBasisChange_self h hu))
    (matEq_trans (tensorBasisChange_compose V V h hu) (tensorBasisChange_self h hv))

theorem tensorBasisChange_intertwines (A h : PTm n)
    (hu : Γ ⊢[PRAAx] fullColumns U m m) (hv : Γ ⊢[PRAAx] fullColumns V m m) :
    let d := m*h
    let S := tensorBasisChange U V m h
    Γ ⊢[PRAAx] matEq (matMul (inBasis A U m h) S d d d)
      (matMul S (inBasis A V m h) d d d) d d := by
  dsimp only [tensorBasisChange,inBasis]
  ipra_mat_mul [right_inverse_id_right h (left_inverse _ _ _ hu),
    right_inverse_id_right h (left_inverse _ _ _ hv)]

theorem tensorBasisChange_summand (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (out : Γ ⊢[PRAAx] resolved E a A m h t)
    (hu : Γ ⊢[PRAAx] fullColumns U m m) (hv : Γ ⊢[PRAAx] fullColumns V m m) :
    let d := m*h
    let S := tensorBasisChange U V m h
    Γ ⊢[PRAAx] matEq (matMul (summand (inBasis A U m h) m h t) S d d d)
      (matMul S (summand (inBasis A V m h) m h t) d d d) d d :=
  matEq_symm (split_intertwine alg out.andE₁ (tensorBasisChange_block U V m alg)
    (matEq_symm (tensorBasisChange_intertwines A h hu hv)))

#print axioms tensorBasisChange_kron
#print axioms tensorBasisChange_block
#print axioms tensorBasisChange_self
#print axioms tensorBasisChange_compose
#print axioms tensorBasisChange_inverse
#print axioms tensorBasisChange_intertwines
#print axioms tensorBasisChange_summand

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
