import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Transport of a kernel test by two ideal multipliers -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg)
open RationalAlgebraQuotient (view scalar)

variable {r : ℕ} {Γ : List (Fm PTm r)} {E e S d b c k U V Y Y' Z W W' : PTm r}

/-- Transfer Y' Z = k W by the action. The two multipliers transport
Y' to Y and W to W' in opposite directions of the membership test. -/
theorem twisted_kernel_product (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d Y' Z) (scaleMat (natCode k) W d one) d one)
    (u : Γ ⊢[PRAAx] matEq (algMul E d U (matMul S W d d one))
      (scaleMat (natCode b) W' d one) d one)
    (v : Γ ⊢[PRAAx] matEq (algMul E d V (matMul S Y' d d one))
      (scaleMat (natCode c) Y d one) d one) :
    Γ ⊢[PRAAx] matEq
      (algMul E d Y (algMul E d (scaleMat (natCode c) U d one) (matMul S Z d d one)))
      (scaleMat (natCode k) (algMul E d (scaleMat (natCode b) V d one) W') d one) d one := by
  have q := action_product comm act eq
  ipra_alg_expr comm with [q,u,v]
  linear_combination view comm U * view comm V * q + scalar comm (natCode k) * view comm V * u -
    view comm U * view comm (matMul S Z d d one) * v

#print axioms twisted_kernel_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
