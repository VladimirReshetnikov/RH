import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Interchanging two quotients by the same positive scalar

From TW = pG and ZW = pF we get GZ = TF by cancellation. A second
linear identity computes the quotient after replacing S by ZS + W. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg)
open RationalAlgebraQuotient (view)
open RationalLevelBasis (cancel_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T S R Z W F G p : PTm n}

theorem quotient_interchange (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (hp : Γ ⊢[PRAAx] le one p)
    (tw : Γ ⊢[PRAAx] matEq (algMul E d T W) (scaleMat (natCode p) G d one) d one)
    (zw : Γ ⊢[PRAAx] matEq (algMul E d Z W) (scaleMat (natCode p) F d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d G Z) (algMul E d T F) d one := by
  apply cancel_scale hp
  ipra_alg_expr comm with [tw,zw]
  linear_combination view comm T * zw - view comm Z * tw

theorem patched_product (Z : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (ts : Γ ⊢[PRAAx] matEq (algMul E d T S) (scaleMat (natCode p) R d one) d one)
    (tw : Γ ⊢[PRAAx] matEq (algMul E d T W) (scaleMat (natCode p) G d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d (matAdd (algMul E d Z S) W d one) T)
      (scaleMat (natCode p) (matAdd (algMul E d Z R) G d one) d one) d one := by
  ipra_alg_expr comm with [ts,tw]
  linear_combination view comm Z * ts + tw

#print axioms quotient_interchange
#print axioms patched_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
