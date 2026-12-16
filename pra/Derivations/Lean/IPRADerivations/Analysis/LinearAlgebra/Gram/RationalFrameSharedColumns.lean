import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralTail

/-! # Tail agreement through equal representative matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalLocalDefect (matEq_subMat)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S U V p r j i : PTm n}

private theorem equal_column (eq : Γ ⊢[PRAAx] matEq U V p r) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] matEq (colVec U p i) (colVec V p i) p one := by
  have bound : Γ ⊢[PRAAx] le (i+one) r := by ipra_le! with [hi]
  exact matEq_subMat (le_congr (zero_add p).eqSymm (.eqRefl _) (le_refl p)) bound eq

theorem agree_tail_trans (l : Γ ⊢[PRAAx] agreeTail R U p r j)
    (rgt : Γ ⊢[PRAAx] agreeTail S V p r j) (eq : Γ ⊢[PRAAx] matEq U V p r) :
    Γ ⊢[PRAAx] agreeTail R S p r j := by
  unfold agreeTail
  ipra_enter [hi,hj] with [l,rgt,eq] using [subst_agreeTail,subst_matEq,subst_colVec]
  exact matEq_trans (agree_tail_at l hi hj)
    (matEq_trans (equal_column eq hi) (matEq_symm (agree_tail_at rgt hi hj)))

#print axioms agree_tail_trans

end LeanProofs.IPRA.Analysis.RationalSplitColumn
