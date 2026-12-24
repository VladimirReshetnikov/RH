import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Applying the cyclic action to the input of an orbit product

The action intertwines the two iteration matrices. Evaluating their
powers on the unit rotates every factor of the product at once. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power power_intertwine)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d k : PTm n}

theorem orbitProduct_rotate (X j : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d (matMul S X d d one) j)
      (matMul S (orbitProduct E e S d X j) d d one) d one := by
  let A := matMul (regRep E d (matMul S X d d one)) S d d d
  let B := matMul (regRep E d X) S d d d
  have h := matEq_trans (matMul_congr_left S d d d (respects_matrix comm act X))
    (matMul_assoc S (regRep E d X) S d d d d)
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_replace_right (power A d j) d unit),
    matMul_congr_left e d d one (power_intertwine j h),
    matMul_assoc S (power B d j) e d d d one]

theorem orbitProduct_invariant (X : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one)
    (per : Γ ⊢[PRAAx] matEq (power S d k) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d (matMul S X d d one) k)
      (orbitProduct E e S d X k) d one :=
  matEq_trans (orbitProduct_rotate X k comm act unit) (orbitProduct_fixed X comm act unit per)

#print axioms orbitProduct_rotate
#print axioms orbitProduct_invariant

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
