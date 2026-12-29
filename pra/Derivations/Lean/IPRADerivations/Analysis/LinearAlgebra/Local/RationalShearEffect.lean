import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPatchEffect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualLinear

/-! # A finite test for a prescribed change of an action

X is the numerator of a fractional shear, and Y specifies the
desired change modulo p^k. The two equations have depths a+k
and 2a+k. They only involve integral powers of p. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k D K L X Y m : PTm n}

def shearEffect (p a k K X Y m : PTm n) :=
  integralRect p X m m ⋏ integralRect p Y m m ⋏
  matEq (matMul X X m m m) (zeroMat m m) m m ⋏
  modAt p (a+k) (matAdd (matMul K X m m m)
    (scaleMat (natCode (pw p a)) (matMul K Y m m m) m m) m m) (matMul X K m m m) m m ⋏
  bound p (matMul (matMul X K m m m) X m m m) m m (ZT.ofNat (a+(a+k)))

ipra_subst shearEffect [subst_integralRect,subst_matEq,subst_zeroMat,subst_modAt,
  subst_bound,subst_matMul,subst_matAdd,subst_scaleMat,subst_natCode,subst_ap2,ZT.subst_ofNat]

theorem shearEffect.realize (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] neg (dvd p D))
    (ik : Γ ⊢[PRAAx] integerRect K m m) (h : Γ ⊢[PRAAx] shearEffect p a k K X Y m) :
    let U := movedAction K (patchMove p a k D X m) m
    Γ ⊢[PRAAx] integerRect U m m ⋏ modAt p k U (matMul K (shear Y m) m m m) m m := by
  unfold shearEffect at h
  ipra_obtain ⟨ix,iy,sq,eq,small⟩ := h
  exact patchMove_action_effect hp hk hd ix iy sq ik eq small

theorem shearEffect.dual (hp : Γ ⊢[PRAAx] prime p) (il : Γ ⊢[PRAAx] integralRect p L m m)
    (kl : Γ ⊢[PRAAx] modAt p (a+k) (matMul (transpose K m m) L m m m) (identityMat m) m m)
    (lk : Γ ⊢[PRAAx] modAt p (a+k) (matMul L (transpose K m m) m m m) (identityMat m) m m)
    (small : Γ ⊢[PRAAx] bound p (matMul (matMul X (transpose L m m) m m m) X m m m) m m
      (ZT.ofNat (a+(a+k))))
    (h : Γ ⊢[PRAAx] shearEffect p a k K X Y m) :
    Γ ⊢[PRAAx] shearEffect p a k L (dualMove X m) (dualMove Y m) m := by
  unfold shearEffect at h ⊢
  ipra_obtain ⟨ix,iy,sq,eq,_⟩ := h
  exact ipra_and [dualMove_integral hp ix,dualMove_integral hp iy,dualMove_square_zero sq,
    dualMove_linear hp il ix iy kl lk eq,dualMove_quadratic hp small]

#print axioms shearEffect.realize
#print axioms shearEffect.dual

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
