import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicActionInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Inverting a periodic algebra action

Apply the forward action law to the inverse image of X, then cancel
the action on each side to obtain the inverse action law. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg regRep regRep_congr_matEq stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d N : PTm n}

theorem back_apply (X : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul (backAction S d N) (matMul S X d d one) d d one) X d one :=
  matMul_inverse_pair_left X one (back_left hn period)

theorem apply_back (X : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul S (matMul (backAction S d N) X d d one) d d one) X d one :=
  matMul_inverse_pair_left X one (back_right hn period)

theorem back_matrix (c : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) (X : PTm n) :
    let T := backAction S d N
    Γ ⊢[PRAAx] matEq (matMul (regRep E d (matMul T X d d one)) T d d d)
      (matMul T (regRep E d X) d d d) d d := by
  intro T
  let Y := matMul T X d d one
  have swap := matEq_trans (matEq_symm (respects_matrix c act Y))
    (matMul_congr_left S d d d (regRep_congr_matEq (E := E) (apply_back X hn period)))
  refine matEq_trans (matEq_symm (matMul_inverse_pair_left
    (matMul (regRep E d Y) T d d d) d (back_left hn period))) ?_
  exact matMul_congr_right T d d d (matEq_trans (matMul_replace_left T d swap)
    (matMul_inverse_pair_right (regRep E d X) d (back_right hn period)))

theorem back_respects (c : Γ ⊢[PRAAx] isCommRatAlg E e d) (act : Γ ⊢[PRAAx] respects E S d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] respects E (backAction S d N) d := by
  unfold respects
  ipra_enter [_hj] with [c,act,hn,period] using [subst_isCommRatAlg,subst_respects,
    subst_matEq,subst_identityMat,subst_power,subst_backAction]
  ipra_scope j _ _ shifting [d]
  exact back_matrix c act hn period (stdCol d' j)

#print axioms back_apply
#print axioms apply_back
#print axioms back_matrix
#print axioms back_respects

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
