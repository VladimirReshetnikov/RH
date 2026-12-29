import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScalePrecision

/-! # Recovering a matrix from an approximate frame intertwiner

Cancelling the frame on the left costs the exponent of its scale.
An integral input then gives integral recovered coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e k s i A m b r B C D U X Y : PTm n}

theorem frameScale_recover_at (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p s i A m b r B C D U)
    (depth : Γ ⊢[PRAAx] le (a+e) k)
    (go : let P := frameScale (natCode (pw p a)) B C D U m b r
      Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m) :
    Γ ⊢[PRAAx] modAt p e X (inScaledFrame p a B C D U m b r Y) m m := by
  refine congrAt hp (leftAt_cleared hp (frameScale_clear_integral a hp x)
    (lowerAt depth go)) ?_ (matEq_refl _ _ _)
  ipra_mat_mul [(frameScale_inverse a hp x).andE₂]

theorem inScaledFrame_integral_of_at (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (h : Γ ⊢[PRAAx] modAt p e X (inScaledFrame p a B C D U m b r Y) m m) :
    Γ ⊢[PRAAx] integralRect p (inScaledFrame p a B C D U m b r Y) m m :=
  integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (transfer hp (of_integral hp ix) (lowerAt (zero_le _) h))

#print axioms frameScale_recover_at
#print axioms inScaledFrame_integral_of_at

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
