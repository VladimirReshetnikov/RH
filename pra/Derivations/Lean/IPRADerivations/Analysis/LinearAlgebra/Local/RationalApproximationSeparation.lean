import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnGauge
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationImage

/-! # Separation forces the approximation shift to vanish

After applying a rectangular map X, the scaled correction is a
difference of two controlled columns. The estimate on its size
contradicts the lower bound for nonzero shifts. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalColumnHeight (Gauge)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : PTm n → PTm n}
variable {d r X V W Y Z K m a A b g Q l P : PTm n}

theorem shift_zero (hs : Gauge Γ r s)
    (ix : Γ ⊢[PRAAx] integerRect X r d) (iy : Γ ⊢[PRAAx] integerRect Y r one)
    (hx : Γ ⊢[PRAAx] matEq (matMul X V r d one) (scaleMat (natCode a) Y r one) r one)
    (ha : Γ ⊢[PRAAx] le a A) (hm : Γ ⊢[PRAAx] le one m)
    (hq : Γ ⊢[PRAAx] lt ((K+one)*g) Q) (hy : Γ ⊢[PRAAx] le (s Y) (b*m))
    (hj : Γ ⊢[PRAAx] le one (P*A*b)) (hl : Γ ⊢[PRAAx] le l P)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (iw : Γ ⊢[PRAAx] integerRect W d one)
    (hw : Γ ⊢[PRAAx] matEq W (matAdd (scaleMat (natCode l) V d one)
      (scaleMat (natCode (P*A*b*Q)) Z d one) d one) d one)
    (upper : Γ ⊢[PRAAx] le (s (matMul X W r d one)) (K*(P*A*b)*m))
    (lower : Γ ⊢[PRAAx] vecZero Z d ⋎ le m (g*s (matMul X Z r d one))) :
    Γ ⊢[PRAAx] vecZero Z d := by
  have bound := hs.difference (integer_mul ix iz) (integer_mul ix iw) iy (image_shift hx hw)
  have small := below_separation hm hq (cancel_error hj hl ha upper hy bound)
  ipra_tauto with [lower,small]

#print axioms shift_zero

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
