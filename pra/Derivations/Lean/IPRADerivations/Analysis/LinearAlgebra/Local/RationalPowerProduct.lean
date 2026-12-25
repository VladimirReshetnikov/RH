import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode
import IPRADerivations.Foundations.BoundedInduction

/-! # Powers of a multiplicative action preserve product codes

The matrix identity iterates the action on both factors. Canonical
matrix products then give equality of the two output codes. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg algMul subst_algMul
  regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d S : PTm n}

private theorem power_product_matrix (i X Y : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matEq (matMul (power S d i) (algMul E d X Y) d d one)
      (algMul E d (matMul (power S d i) X d d one) (matMul (power S d i) Y d d one)) d one := by
  ipra_binduct i using [subst_matEq,subst_matMul,subst_power,subst_algMul]
  · have start (Z : PTm n) := matEq_trans
      (matMul_congr_left Z d d one (matEq_of_eq (power_zero (Γ := Γ) S d)))
      (matMul_id_left Z d one)
    exact matEq_trans (start (algMul E d X Y))
      (matEq_matMul (regRep_congr_matEq (E := E) (matEq_symm (start X))) (matEq_symm (start Y)))
  · ipra_step [ih] with [c,h] using [subst_isCommRatAlg,subst_respects,
      subst_matEq,subst_matMul,subst_power,subst_algMul]
    ipra_scope j _ Δ shifting [E,S,d,X,Y]
    have advance (Z : PTm (n+1)) : Δ ⊢[PRAAx]
        matEq (matMul S' (matMul (power S' d' j) Z d' d' one) d' d' one)
          (matMul (power S' d' (succ j)) Z d' d' one) d' one :=
      matMul_replace_left Z one (matEq_symm (matEq_of_eq (power_succ S' d' j)))
    exact ipra_chain matEq_trans [
      matEq_symm (advance (algMul E' d' X' Y')),
      matMul_congr_right S' d' d' one ih,
      respects_at c h (matMul (power S' d' j) X' d' d' one) (matMul (power S' d' j) Y' d' d' one),
      matEq_matMul (regRep_congr_matEq (E := E') (advance X')) (advance Y')]

theorem power_product (i X Y : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matMul (power S d i) (algMul E d X Y) d d one ≐
      algMul E d (matMul (power S d i) X d d one) (matMul (power S d i) Y d d one) :=
  product_code (power_product_matrix i X Y c h)

#print axioms power_product

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
