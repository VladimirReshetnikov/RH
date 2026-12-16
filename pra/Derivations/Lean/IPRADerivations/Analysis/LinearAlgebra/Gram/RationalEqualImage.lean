import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Containment of column spaces at equal width

If V spans the independent columns of Y and has the same width,
any left inverse of Y reads the coordinates of V in Y. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {L Y V S q m : PTm n}

theorem reverse_span (left : Γ ⊢[PRAAx] matEq (matMul L Y q m q) (identityMat q) q q)
    (span : Γ ⊢[PRAAx] matEq (matMul V S m q q) Y m q) :
    Γ ⊢[PRAAx] matEq (matMul Y (matMul L V q m q) m q q) V m q := by
  have inv := matEq_trans (matMul_assoc L V S q m q q)
    (matEq_trans (matMul_congr_right L q m q span) left)
  have back := right_of_equal_width (.eqRefl q) inv
  refine matEq_trans (matMul_congr_left _ m q q (matEq_symm span)) ?_
  exact matEq_trans (matMul_assoc V S _ m q q q)
    (matEq_trans (matMul_congr_right V m q q back) (matMul_id_right V m q))

#print axioms reverse_span

end LeanProofs.IPRA.Analysis.RationalBlockRank
