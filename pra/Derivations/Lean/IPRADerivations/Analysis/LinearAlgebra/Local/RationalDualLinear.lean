import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChangeMarking
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualSquareZero

/-! # Linear and quadratic shear conditions on a dual chart

Take the negative transpose of the linear equation and multiply by
the inverse transpose on both sides. Congruences for the two inverse
products suffice. In the quadratic term the two signs cancel. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s m H J L Y R : PTm n}

theorem dualMoveAt (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] modAt p s Y R m m) :
    Γ ⊢[PRAAx] modAt p s (dualMove Y m) (dualMove R m) m m := by
  refine of_equal hp ?_ (neg_bound hp (transposeAt hp h))
  unfold dualMove
  ipra_mat_expr

theorem dualMove_linear (hp : Γ ⊢[PRAAx] prime p)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (jl : Γ ⊢[PRAAx] modAt p s (matMul (transpose J m m) L m m m) (identityMat m) m m)
    (lj : Γ ⊢[PRAAx] modAt p s (matMul L (transpose J m m) m m m) (identityMat m) m m)
    (eq : Γ ⊢[PRAAx] modAt p s (matAdd (matMul J Y m m m)
      (scaleMat (natCode H) (matMul J R m m m) m m) m m) (matMul Y J m m m) m m) :
    let Z := dualMove Y m
    let S := dualMove R m
    Γ ⊢[PRAAx] modAt p s (matAdd (matMul L Z m m m)
      (scaleMat (natCode H) (matMul L S m m m) m m) m m) (matMul Z L m m m) m m := by
  have iz := dualMove_integral hp iy
  have left := addAt hp (leftAt hp (integralRect_matMul _ _ _ _ _ _ hp il iz) jl)
    (scaleAt H hp (leftAt hp (integralRect_matMul _ _ _ _ _ _ hp il (dualMove_integral hp ir)) jl))
  have middle := rightAt hp (leftAt hp il (dualMoveAt hp eq)) il
  have right := rightAt hp lj (integralRect_matMul _ _ _ _ _ _ hp iz il)
  dsimp only
  refine transAt hp (congrAt hp (symmAt hp left) ?_ ?_)
    (transAt hp middle (congrAt hp right ?_ ?_)) <;> unfold dualMove <;> ipra_mat_expr

theorem dualMove_quadratic {t : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] bound p (matMul (matMul Y (transpose L m m) m m m) Y m m m) m m t) :
    let Z := dualMove Y m
    Γ ⊢[PRAAx] bound p (matMul (matMul Z L m m m) Z m m m) m m t := by
  dsimp only [dualMove]
  refine of_equal hp ?_ (bound_transpose hp small)
  ipra_mat_expr

#print axioms dualMoveAt
#print axioms dualMove_linear
#print axioms dualMove_quadratic

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
