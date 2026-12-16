import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Two-sided rectangular inverses force equal dimensions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitWidth

open_ipra
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_id matTrace_mul_cyclic)
open RationalOrthogonalBasis (natCode_inj)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem width {X Y m q : PTm n}
    (xy : Γ ⊢[PRAAx] matEq (matMul X Y m q m) (identityMat m) m m)
    (yx : Γ ⊢[PRAAx] matEq (matMul Y X q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] m ≐ q := by
  have left := (matTrace_congr_matEq xy).eqTrans (matTrace_id m)
  have right := (matTrace_congr_matEq yx).eqTrans (matTrace_id q)
  exact natCode_inj (rationalEq_of_eq
    (left.eqSymm.eqTrans ((matTrace_mul_cyclic X Y m q).eqTrans right)))

#print axioms width

end LeanProofs.IPRA.Analysis.RationalSplitWidth
