import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantCoordinates

/-! # Test invariance on a spanning list of columns

For an inclusion F and a spanning list W, suppose E sends F W to F T.
Then E preserves the range of F. Its coordinate map is T R for every
right inverse R of W. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns leftInverse left_inverse rightInverse right_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F E W R T M b k s : PTm n}

theorem coordinate_generators (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (act : Γ ⊢[PRAAx] matEq (matMul E (matMul F W b k s) b b s) (matMul F T b k s) b s) :
    Γ ⊢[PRAAx] matEq (matMul (coordinateMap F E b k) W k k s) T k s := by
  let L := leftInverse F b k
  have read := matEq_trans (matMul_assoc E F W b b k s) act
  exact matEq_trans (matMul_assoc L (matMul E F b b k) W k b k s)
    (matEq_trans (matMul_congr_right L k b s read)
      (matEq_trans (matEq_symm (matMul_assoc L F T k b k s))
        (matEq_trans (matMul_congr_left T k k s (left_inverse F b k hf)) (matMul_id_left T k s))))

theorem recover_from_generators {X Y : PTm n}
    (inv : Γ ⊢[PRAAx] matEq (matMul W R k s k) (identityMat k) k k)
    (act : Γ ⊢[PRAAx] matEq (matMul X W b k s) Y b s) :
    Γ ⊢[PRAAx] matEq X (matMul Y R b s k) b k := by
  refine matEq_trans (matEq_symm (matMul_id_right X b k)) ?_
  refine matEq_trans (matMul_congr_right X b k k (matEq_symm inv)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc X W R b k s k)) (matMul_congr_left R b s k act)

theorem coordinate_of_generators (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (inv : Γ ⊢[PRAAx] matEq (matMul W R k s k) (identityMat k) k k)
    (act : Γ ⊢[PRAAx] matEq (matMul E (matMul F W b k s) b b s) (matMul F T b k s) b s) :
    Γ ⊢[PRAAx] matEq (coordinateMap F E b k) (matMul T R k s k) k k :=
  recover_from_generators inv (coordinate_generators hf act)

theorem invariant_of_generators (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (hw : Γ ⊢[PRAAx] fullColumns (transpose W k s) s k)
    (act : Γ ⊢[PRAAx] matEq (matMul E (matMul F W b k s) b b s) (matMul F T b k s) b s) :
    Γ ⊢[PRAAx] invariantColumns F E b k := by
  let R := rightInverse W k s
  let X := matMul E F b b k
  have inv := right_inverse W k s hw
  have read := matEq_trans (matMul_assoc E F W b b k s) act
  refine matEq_trans (matMul_assoc F (leftInverse F b k) X b k b k) ?_
  refine matEq_trans (matMul_congr_right F b k k (coordinate_of_generators hf inv act)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc F T R b k s k))
    (matEq_symm (recover_from_generators inv read))

theorem invariant_of_substitution (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (hw : Γ ⊢[PRAAx] fullColumns (transpose W k s) s k)
    (act : Γ ⊢[PRAAx] matEq (matMul E (matMul F W b k s) b b s)
      (matMul (matMul F W b k s) M b s s) b s) :
    Γ ⊢[PRAAx] invariantColumns F E b k :=
  invariant_of_generators hf hw (matEq_trans act (matMul_assoc F W M b k s s))

#print axioms coordinate_generators
#print axioms recover_from_generators
#print axioms coordinate_of_generators
#print axioms invariant_of_generators
#print axioms invariant_of_substitution

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
