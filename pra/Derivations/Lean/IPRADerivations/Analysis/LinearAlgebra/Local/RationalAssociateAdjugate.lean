import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHeightTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest

/-! # Recovering the unit in a balanced associate up to a norm -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCoupled (algMul_comm)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans)
open RationalLocalInversion (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul algCoords_regRep)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalGaugeMinimum (image_adjugate)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v u w b J : PTm n}

/-- If b = vu and uw = 1, then multiplying v by the adjugate column
of b gives the same multiple of w. -/
theorem associate_adjugate (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (pair : Γ ⊢[PRAAx] inversePair E e d u w)
    (ib : Γ ⊢[PRAAx] integerRect (algMul E d v u) d one)
    (live : Γ ⊢[PRAAx] neg (vecZero (algMul E d v u) d)) :
    let b := algMul E d v u
    Γ ⊢[PRAAx] matEq (algMul E d v (unitInverse E e d b))
      (scaleMat (natCode (norm E d b)) w d one) d one := by
  have alg := field.andE₁
  have step := image_adjugate e (integer_regular base ib) (norm_nonzero field live)
  have old := matEq_symm (associate_cancel alg.andE₁ v pair)
  have next := matEq_symm (matEq_trans (algMul_comm alg e w) (algCoords_regRep E e d w alg.andE₁))
  exact transfer_scaled alg step old next

#print axioms associate_adjugate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
