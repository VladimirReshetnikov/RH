import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerTransport

/-! # Transport on the first tensor factor

Tensoring a basis change with an identity leaves the second index
untouched. A matrix commuting with the tensor generator then commutes,
in the new basis, with the transported generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B J L T S m : PTm n}

theorem RationalCyclicAction.commutes_in_basis
    (l : Γ ⊢[PRAAx] matEq (matMul L J m m m) (identityMat m) m m)
    (r : Γ ⊢[PRAAx] matEq (matMul J L m m m) (identityMat m) m m)
    (t : Γ ⊢[PRAAx] matEq (matMul J S m m m) (matMul T J m m m) m m)
    (a : Γ ⊢[PRAAx] commutes A T m) :
    Γ ⊢[PRAAx] commutes (matMul L (matMul A J m m m) m m m) S m := by
  have rev : Γ ⊢[PRAAx] matEq (matMul L T m m m) (matMul S L m m m) m m := by
    refine matEq_trans (matEq_symm (matMul_inverse_pair_right _ m r)) ?_
    ipra_mat_mul [matEq_symm t,l]
  unfold commutes at *
  ipra_mat_mul [t,a,rev]

namespace RationalKroneckerProduct

theorem outer_identity (k : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq
      (matMul (matKron A (identityMat k) m m k k) (matKron B (identityMat k) m m k k) (m*k) (m*k) (m*k))
      (identityMat (m*k)) (m*k) (m*k) :=
  matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matEq_trans (matKron_congr_matEq h (matMul_id_left _ _ _)) (matKron_id m k))

theorem commute_outer_generator (k : PTm n)
    (l : Γ ⊢[PRAAx] matEq (matMul L J m m m) (identityMat m) m m)
    (r : Γ ⊢[PRAAx] matEq (matMul J L m m m) (identityMat m) m m)
    (t : Γ ⊢[PRAAx] matEq (matMul T J m m m) (matMul J S m m m) m m)
    (a : Γ ⊢[PRAAx] commutes A (matKron T (identityMat k) m m k k) (m*k)) :
    let b := fun X => matKron X (identityMat k) m m k k
    let h := m*k
    Γ ⊢[PRAAx] commutes (matMul (b L) (matMul A (b J) h h h) h h h) (b S) h :=
  RationalCyclicAction.commutes_in_basis (outer_identity k l) (outer_identity k r)
    (matEq_symm (outer_intertwine (identityMat k) k (matEq_symm t))) a

#print axioms RationalCyclicAction.commutes_in_basis
#print axioms outer_identity
#print axioms commute_outer_generator

end RationalKroneckerProduct
end LeanProofs.IPRA.Analysis
