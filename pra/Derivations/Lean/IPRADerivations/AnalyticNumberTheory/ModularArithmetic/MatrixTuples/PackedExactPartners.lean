import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameKeys
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameCorrection

/-! # Exact partners for two packed matrix codes

An equality of the two indices gives explicit rational matrices. They
are integral at p, have the prescribed digits, and are exactly conjugate.
Conversely, any such pair gives the same index on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect matEq subst_matEq)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U X Y L K : PTm n}

def realizesPair (p a k B C D U m b r X Y L K : PTm n) :=
  integralRect p L m m ⋏ integralRect p K m m ⋏
  localPack p k m m L ≐ X ⋏ localPack p k m m K ≐ Y ⋏
  matEq L (inScaledFrame p a B C D U m b r K) m m

ipra_subst realizesPair [subst_integralRect,subst_localPack,subst_matEq,subst_inScaledFrame]

theorem frameKeys_partners (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (eq : Γ ⊢[PRAAx] sourceKey p a k B C D U m b r X ≐ targetKey p a k B C D U m b r Y) :
    Γ ⊢[PRAAx] realizesPair p a k B C D U m b r (localPack p k m m X) (localPack p k m m Y)
      (frameCorrectSource p a B C D U m b r X Y) (frameCorrectTarget p a B C D U m b r X Y) := by
  have h := keys_match hp (frameScale_integral a hp x) (frameScale_clear_integral a hp x) ix iy eq
  ipra_obtain ⟨il,ik,dx,dy,c⟩ := corrected_frame hp x ix iy h.andE₁ h.andE₂
  exact ipra_and [il,ik,localPack_eq_of_modAt hp il ix dx,localPack_eq_of_modAt hp ik iy dy,c]

theorem frameKeys_realize (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m)) (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m))
    (eq : Γ ⊢[PRAAx] sourceKey p a k B C D U m b r (rationalLift (pw p k) m m X) ≐
      targetKey p a k B C D U m b r (rationalLift (pw p k) m m Y)) :
    let S := rationalLift (pw p k) m m X
    let T := rationalLift (pw p k) m m Y
    Γ ⊢[PRAAx] realizesPair p a k B C D U m b r X Y
      (frameCorrectSource p a B C D U m b r S T) (frameCorrectTarget p a B C D U m b r S T) := by
  have h := frameKeys_partners hp x (integral_rationalLift _ _ _ X hp)
    (integral_rationalLift _ _ _ Y hp) eq
  ipra_rw [localPack_rationalLift_self hp hx,localPack_rationalLift_self hp hy] at h
    using [subst_realizesPair]
  exact h

theorem realizesPair.keys (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m)) (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m))
    (w : Γ ⊢[PRAAx] realizesPair p a k B C D U m b r X Y L K) :
    Γ ⊢[PRAAx] sourceKey p a k B C D U m b r (rationalLift (pw p k) m m X) ≐
      targetKey p a k B C D U m b r (rationalLift (pw p k) m m Y) := by
  ipra_obtain ⟨il,ik,dx,dy,c⟩ := w
  have ip := frameScale_integral a hp x
  have ir := frameScale_clear_integral a hp x
  have ix := integral_rationalLift (pw p k) m m X hp
  have iy := integral_rationalLift (pw p k) m m Y hp
  have ex := modAt_of_localPack_eq hp ix il ((localPack_rationalLift_self hp hx).eqTrans dx.eqSymm)
  have ey := modAt_of_localPack_eq hp ik iy (dy.eqTrans (localPack_rationalLift_self hp hy).eqSymm)
  exact (forwardKey_congr hp ip ir ix il ex).eqTrans
    ((frameKeys_eq k hp x il ik c).eqTrans (reverseKey_congr hp ip ir ik iy ey))

#print axioms frameKeys_partners
#print axioms frameKeys_realize
#print axioms realizesPair.keys

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
