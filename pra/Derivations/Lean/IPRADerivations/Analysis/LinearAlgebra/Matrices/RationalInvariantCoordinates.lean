import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Coordinates of an injective map on an invariant column space

The projection F L need only fix E F. Restricting a left inverse of E
gives a left inverse on coordinates. The restricted matrices are square,
so this also gives a right inverse without a second invariance assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse full_of_left_inverse)
open RationalIndependentColumns (right_of_equal_width)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F L E V A b k : PTm n}

def coordinateMap (F E b k : PTm n) := restrict F (leftInverse F b k) E b k

def invariantColumns (F E b k : PTm n) :=
  let P := matMul F (leftInverse F b k) b k b
  let X := matMul E F b b k
  matEq (matMul P X b b k) X b k

ipra_subst coordinateMap [subst_restrict,subst_leftInverse]
ipra_subst invariantColumns [subst_matEq,subst_matMul,subst_leftInverse]

theorem coordinate_intertwine (h : Γ ⊢[PRAAx] invariantColumns F E b k) :
    Γ ⊢[PRAAx] matEq (matMul F (coordinateMap F E b k) b k k) (matMul E F b b k) b k :=
  matEq_trans (matEq_symm (matMul_assoc F (leftInverse F b k) (matMul E F b b k) b k b k)) h

theorem restrict_left_inverse (split : Γ ⊢[PRAAx] matEq (matMul L F k b k) (identityMat k) k k)
    (inv : Γ ⊢[PRAAx] matEq (matMul V E b b b) (identityMat b) b b)
    (act : Γ ⊢[PRAAx] matEq (matMul F A b k k) (matMul E F b b k) b k) :
    Γ ⊢[PRAAx] matEq (matMul (restrict F L V b k) A k k k) (identityMat k) k k := by
  have back := matEq_trans (matMul_assoc V F A b b k k)
    (matEq_trans (matMul_congr_right V b b k act)
      (matEq_trans (matEq_symm (matMul_assoc V E F b b b k))
        (matEq_trans (matMul_congr_left F b b k inv) (matMul_id_left F b k))))
  exact matEq_trans (matMul_assoc L (matMul V F b b k) A k b k k)
    (matEq_trans (matMul_congr_right L k b k back) split)

theorem coordinate_inverse (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (inv : Γ ⊢[PRAAx] matEq (matMul E V b b b) (identityMat b) b b)
    (h : Γ ⊢[PRAAx] invariantColumns F E b k) :
    Γ ⊢[PRAAx] matEq (matMul (coordinateMap F E b k) (coordinateMap F V b k) k k k)
      (identityMat k) k k :=
  right_of_equal_width (.eqRefl k) (restrict_left_inverse (left_inverse _ _ _ hf)
    (right_of_equal_width (.eqRefl b) inv) (coordinate_intertwine h))

theorem coordinate_full (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (he : Γ ⊢[PRAAx] fullColumns E b b) (h : Γ ⊢[PRAAx] invariantColumns F E b k) :
    Γ ⊢[PRAAx] fullColumns (coordinateMap F E b k) k k :=
  full_of_left_inverse (restrict_left_inverse (left_inverse _ _ _ hf)
    (left_inverse _ _ _ he) (coordinate_intertwine h))

theorem coordinate_section (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (he : Γ ⊢[PRAAx] fullColumns E b b) (h : Γ ⊢[PRAAx] invariantColumns F E b k) :
    let A := coordinateMap F E b k
    let B := coordinateMap F (leftInverse E b b) b k
    Γ ⊢[PRAAx] matEq (matMul A B k k k) (identityMat k) k k ⋏
      matEq (matMul F A b k k) (matMul E F b b k) b k := by
  have act := coordinate_intertwine h
  have back := restrict_left_inverse (left_inverse _ _ _ hf) (left_inverse _ _ _ he) act
  exact .andI (right_of_equal_width (.eqRefl k) back) act

#print axioms coordinate_intertwine
#print axioms restrict_left_inverse
#print axioms coordinate_inverse
#print axioms coordinate_full
#print axioms coordinate_section

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
