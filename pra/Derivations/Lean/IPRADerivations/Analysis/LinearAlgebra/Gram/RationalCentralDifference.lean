import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralTail
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedColumn

/-! # Recover the product with the lower block from agreement on shared columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S P A Y K p r j : PTm n}

theorem shared_product (adj : Γ ⊢[PRAAx] matEq (matMul A Y r r r) K r r)
    (rows : Γ ⊢[PRAAx] agreeTop Y P j r)
    (shared : Γ ⊢[PRAAx] agreeTail (matMul R A p r r) (matMul S A p r r) p r j) :
    let X := matSub R S p r
    Γ ⊢[PRAAx] matEq (matMul X (matMul A P r r r) p r r) (matMul X K p r r) p r := by
  intro X
  refine matEq_trans (matEq_symm (matMul_assoc X A P p r r r)) ?_
  exact matEq_trans (matEq_symm (truncate (tail_of_agree shared) rows))
    (matEq_trans (matMul_assoc X A Y p r r r) (matMul_congr_right X p r r adj))

#print axioms shared_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
