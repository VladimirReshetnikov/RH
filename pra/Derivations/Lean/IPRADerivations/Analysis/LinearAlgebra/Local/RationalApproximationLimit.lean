import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnApproximation

/-! # Bounding the height of a preimage by simultaneous approximation

Suppose XV = aY with a ≤ A. An upper bound on X, a size bound
on Y and a lower bound on every nonzero integral image imply
a uniform bound Q^d A b on the height of V. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open RationalColumnHeight (Gauge height height_congr height_scale le_of_entries)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : PTm n → PTm n}
variable {d r X V W Y Z K m a A b g Q l P : PTm n}

theorem height_limit (hs : Gauge Γ r s)
    (ix : Γ ⊢[PRAAx] integerRect X r d) (iy : Γ ⊢[PRAAx] integerRect Y r one)
    (hx : Γ ⊢[PRAAx] matEq (matMul X V r d one) (scaleMat (natCode a) Y r one) r one)
    (ha : Γ ⊢[PRAAx] le a A) (hm : Γ ⊢[PRAAx] le one m)
    (hq : Γ ⊢[PRAAx] lt ((K+one)*g) Q) (hy : Γ ⊢[PRAAx] le (s Y) (b*m))
    (iv : Γ ⊢[PRAAx] integerRect V d one)
    (hA : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one b)
    (upper : ∀ {W}, (Γ ⊢[PRAAx] integerRect W d one) →
      (Γ ⊢[PRAAx] le (s (matMul X W r d one)) (K*height W d*m)))
    (lower : ∀ {Z}, (Γ ⊢[PRAAx] integerRect Z d one) →
      (Γ ⊢[PRAAx] vecZero Z d ⋎ le m (g*s (matMul X Z r d one)))) :
    Γ ⊢[PRAAx] le (height V d) (pw Q d*A*b) := by
  have pos : Γ ⊢[PRAAx] le one Q := lt_of_le_of_lt (zero_le _) hq
  have hj := Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le pos d) hA) hb
  ipra_rcases approximate iv hj pos as ⟨start,stop,iz,iw,fit,hw⟩
  have cap := le_of_entries iw fit
  have top := le_trans (upper iw) (mul_le_mul_right m (mul_le_mul_left K cap))
  have hz := shift_zero hs ix iy hx ha hm hq hy hj stop iz iw hw top (lower iz)
  have e := height_congr iw (integer_scale _ iv) (unshift hw hz)
  exact le_trans (le_congr (one_mul _) (e.eqTrans (height_scale _ iv)).eqSymm
    (mul_le_mul_right (height V d) start)) cap

#print axioms height_limit

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
