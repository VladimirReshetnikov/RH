import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSplittingTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Transporting one fixed splitting to rational coordinates

The change of coordinates is computed from U alone. Its regular
action is U tensored with the coefficient identity. This makes
the transported matrix available before choosing a local row. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra


open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matKron isBlockAlgMat_matMul)
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse right_inverse_id_right)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A m h t U : PTm n}

def inBasis (A U m h : PTm n) :=
  let d := m*h
  let Q := matKron U (identityMat h) m m h h
  let J := matKron (leftInverse U m m) (identityMat h) m m h h
  matMul (matMul Q A d d d) J d d d

ipra_subst inBasis [subst_matMul,subst_matKron,subst_identityMat,subst_leftInverse]

theorem basis_intertwines (A h : PTm n) (hu : Γ ⊢[PRAAx] fullColumns U m m) :
    let Q := matKron U (identityMat h) m m h h
    let d := m*h
    Γ ⊢[PRAAx] matEq (matMul (inBasis A U m h) Q d d d) (matMul Q A d d d) d d :=
  matMul_inverse_pair_right _ _ (right_inverse_id_right h (left_inverse _ _ _ hu))

theorem resolved_inBasis (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E a m m h A)
    (out : Γ ⊢[PRAAx] resolved E a A m h t)
    (hu : Γ ⊢[PRAAx] fullColumns U m m) :
    let K := inBasis A U m h
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h K ⋏ resolved E a K m h t := by
  have hi := inRegAlg_id E a h alg.andE₁
  have b := isBlockAlgMat_matKron U _ E a m m h hi
  have j := isBlockAlgMat_matKron (leftInverse U m m) _ E a m m h hi
  have k := isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_matMul alg.andE₁ b mem) j
  exact .andI k (resolved_transport alg out k b
    (right_inverse_id_right h (left_inverse _ _ _ hu)) (basis_intertwines A h hu))

#print axioms basis_intertwines
#print axioms resolved_inBasis

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
