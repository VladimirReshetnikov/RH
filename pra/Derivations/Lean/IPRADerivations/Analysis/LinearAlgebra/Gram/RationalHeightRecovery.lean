import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntrySum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Core.OrderCertificates

/-! # Recovering the height of a column from an approximate left inverse -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open RationalEmbeddedLength (entries entries_congr entries_add entries_mul)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul identityMat matEq matEq_trans matMul_congr_left)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalBlockTriangular (matAdd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T E m d Q B D X H : PTm n}

/-- If T A recovers the scaled identity up to E, then bounds on the
entries of T, E and A X control the height of X. Only X is integral. -/
theorem recovery (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode Q) (identityMat d) d d)
      (matAdd (matMul T A d m d) E d d) d d)
    (decoder : Γ ⊢[PRAAx] entries T d m B) (err : Γ ⊢[PRAAx] entries E d d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (cap : Γ ⊢[PRAAx] entries (matMul A X m d one) m one H) :
    Γ ⊢[PRAAx] le (Q * height X d) (m * (B * H) + d * (D * height X d)) := by
  have step : Γ ⊢[PRAAx] matEq (scaleMat (natCode Q) X d one)
      (matAdd (matMul T (matMul A X m d one) d m one) (matMul E X d d one) d one) d one := by
    refine matEq_trans ?_ (matEq_trans (matMul_congr_left X d d one eq) ?_)
    · ipra_mat_expr
    · ipra_mat_expr
  have bound := entries_add (entries_mul decoder cap) (entries_mul err (entries_height X d))
  exact le_congr (height_scale Q ix) (.eqRefl _)
    (le_of_entries (integer_scale Q ix) (entries_congr step bound))

/-- A quantitative left inverse forces a lower bound on the largest
absolute numerator of the image. -/
theorem lower_of_recovery {R : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode Q) (identityMat d) d d)
      (matAdd (matMul T A d m d) E d d) d d)
    (decoder : Γ ⊢[PRAAx] entries T d m B) (err : Γ ⊢[PRAAx] entries E d d D)
    (pos : Γ ⊢[PRAAx] le one (m * B))
    (room : Γ ⊢[PRAAx] le (m * B * R + d * D) Q)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] le (R * height X d) (height (matMul A X m d one) m) := by
  have high := recovery eq decoder err ix (entries_height _ _)
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 (height X d) * sl room + sl high

#print axioms recovery
#print axioms lower_of_recovery

end LeanProofs.IPRA.Analysis.RationalColumnHeight
