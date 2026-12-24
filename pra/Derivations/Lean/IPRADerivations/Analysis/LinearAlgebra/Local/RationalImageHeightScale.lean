import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageHeightProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws

/-! # Scaling and canceling a transformed height bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height height_congr height_scale)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra (matEq matMul_congr_right matEq_trans)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m d X Y r H K J : PTm n}

theorem imageHeight_scale (iF : Γ ⊢[PRAAx] integerRect F m d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X (scaleMat (natCode r) Y d one) d one) :
    Γ ⊢[PRAAx] imageHeight F m d X ≐ r * imageHeight F m d Y := by
  have e := matEq_trans (matMul_congr_right F m d one eq)
    (scaleMat_mul_left (natCode r) F Y m d one)
  have iv := integer_mul iF iy
  exact (height_congr (integer_mul iF ix) (integer_scale r iv) e).eqTrans (height_scale r iv)

theorem imageHeight_cancel (iF : Γ ⊢[PRAAx] integerRect F m d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X (scaleMat (natCode r) Y d one) d one)
    (pos : Γ ⊢[PRAAx] le one r)
    (cap : Γ ⊢[PRAAx] le (imageHeight F m d X) (K * H * (J * r))) :
    Γ ⊢[PRAAx] le (imageHeight F m d Y) (K * J * H) :=
  Common.mul_cancel_le pos (le_congr (imageHeight_scale iF ix iy eq) (by ipra_ring) cap)

#print axioms imageHeight_scale
#print axioms imageHeight_cancel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
