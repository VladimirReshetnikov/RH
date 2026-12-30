import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Restricting a map that factors through a generating matrix

Suppose B is a basis selected from the columns of W with reader L.
The compression of W R to that basis is L W R B. On any further
stable subspace with basis J the actual inclusion is B J. Neither
reader occurs in the action equation in the original coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra

open RationalCyclicAction (restricted)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {W B L D U R P J N T Z m b d k : PTm n}

theorem compressed_action
    (left : Γ ⊢[PRAAx] matEq (matMul L B d m d) (identityMat d) d d)
    (h : Γ ⊢[PRAAx] restricted (restrict B L U m d) P J N T d k) :
    let V := matMul B J m d k
    Γ ⊢[PRAAx] fullColumns V m k ⋏
      matEq (matMul V T m k k) (matMul (matMul B L m d m) (matMul U V m m k) m m k) m k := by
  intro V
  refine .andI (full_of_left_inverse (matMul_left_inverse left h.andE₂.andE₁)) ?_
  exact ipra_chain matEq_trans [matMul_assoc B J T m d k k,
    matMul_congr_right B m d k (matEq_symm h.andE₁),
    matMul_congr_right B m d k (matMul_assoc L (matMul U B m m d) J d m d k),
    matMul_congr_right B m d k (matMul_congr_right L d m k (matMul_assoc U B J m m d k)),
    matEq_symm (matMul_assoc B L (matMul U V m m k) m d m k)]

theorem generated_action
    (cols : Γ ⊢[PRAAx] matEq (matMul W Z m b d) B m d)
    (back : Γ ⊢[PRAAx] matEq (matMul B D m d b) W m b)
    (left : Γ ⊢[PRAAx] matEq (matMul L B d m d) (identityMat d) d d)
    (form : Γ ⊢[PRAAx] matEq U (matMul W R m b m) m m)
    (h : Γ ⊢[PRAAx] restricted (restrict B L U m d) P J N T d k) :
    let V := matMul B J m d k
    Γ ⊢[PRAAx] fullColumns V m k ⋏ matEq (matMul W (matMul Z J b d k) m b k) V m k ⋏
      matEq (matMul V T m k k) (matMul W (matMul R V b m k) m b k) m k := by
  intro V
  let E := matMul B L m d m
  have act := compressed_action left h
  have fixed : Γ ⊢[PRAAx] matEq (matMul E W m m b) W m b :=
    ipra_chain matEq_trans [matMul_congr_right E m m b (matEq_symm back),
      matEq_symm (matMul_assoc E B D m m d b),
      matMul_congr_left D m d b (ipra_chain matEq_trans [matMul_assoc B L B m d m d,
        matMul_congr_right B m d d left,matMul_id_right B m d]),back]
  refine .andI act.andE₁ (.andI ?_ ?_)
  · exact matEq_trans (matEq_symm (matMul_assoc W Z J m b d k)) (matMul_congr_left J m d k cols)
  exact ipra_chain matEq_trans [act.andE₂,matMul_congr_right E m m k (matMul_congr_left V m m k form),
    matMul_congr_right E m m k (matMul_assoc W R V m b m k),
    matEq_symm (matMul_assoc E W (matMul R V b m k) m m b k),
    matMul_congr_left (matMul R V b m k) m b k fixed]

#print axioms compressed_action
#print axioms generated_action

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
