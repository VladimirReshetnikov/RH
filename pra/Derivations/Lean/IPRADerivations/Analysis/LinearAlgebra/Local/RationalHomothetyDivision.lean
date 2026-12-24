import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Transporting a quotient along a homothety

At the scaled unit and at Z, division by m after the same homothety
gives T and W. Clearing the two positive denominators gives TZ = kW. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (view scalar)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d b m k u Y Y0 T Z Z' W : PTm n}

theorem homothety_division (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (eq0 : Γ ⊢[PRAAx] matEq (algMul E d u (scaleMat (natCode k) e d one))
      (scaleMat (natCode b) Y0 d one) d one)
    (eq1 : Γ ⊢[PRAAx] matEq (algMul E d Y Y0) (scaleMat (natCode m) T d one) d one)
    (eq2 : Γ ⊢[PRAAx] matEq (algMul E d u Z) (scaleMat (natCode b) Z' d one) d one)
    (eq3 : Γ ⊢[PRAAx] matEq (algMul E d Y Z') (scaleMat (natCode m) W d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d T Z) (scaleMat (natCode k) W d one) d one := by
  apply cancel_scale hb
  apply cancel_scale hm
  ipra_alg_expr c with [eq0,eq1,eq2,eq3]
  linear_combination
    scalar c (natCode k) * view c Y * eq2 + scalar c (natCode b) * scalar c (natCode k) * eq3 -
    view c Y * view c Z * eq0 - scalar c (natCode b) * view c Z * eq1

#print axioms homothety_division

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
