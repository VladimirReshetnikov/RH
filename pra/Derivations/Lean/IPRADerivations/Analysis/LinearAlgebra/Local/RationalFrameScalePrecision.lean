import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScaleMotion

/-! # Precision under a change of scale in a complementary frame

Clearing the inverse by p^a gives p^a BC + DU. In either direction
of conjugation only one factor needs clearing, so agreement to a+k
digits gives agreement to k digits. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (integralRect_matAdd matAdd_congr_matEq)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalModuleLength (pInvPow subst_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (integralRect_scaleMat wellFormedRect_scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U X Y : PTm n}

def fromScaledFrame (p a B C D U m b r X : PTm n) :=
  let P := frameScale (natCode (pw p a)) B C D U m b r
  let R := frameScale (pInvPow p a) B C D U m b r
  matMul P (matMul X R m m m) m m m

ipra_subst fromScaledFrame [subst_matMul,subst_frameScale,subst_natCode,subst_pInvPow,subst_ap2]

theorem fromScaledFrame_inScaledFrame (a X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    Γ ⊢[PRAAx] matEq (fromScaledFrame p a B C D U m b r
      (inScaledFrame p a B C D U m b r X)) X m m := by
  dsimp only [fromScaledFrame,inScaledFrame]
  ipra_mat_mul [(frameScale_inverse a hp x).andE₁]

theorem inScaledFrame_fromScaledFrame (a X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    Γ ⊢[PRAAx] matEq (inScaledFrame p a B C D U m b r
      (fromScaledFrame p a B C D U m b r X)) X m m := by
  dsimp only [fromScaledFrame,inScaledFrame]
  ipra_mat_mul [(frameScale_inverse a hp x).andE₂]

theorem frameScale_clear_integral (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    Γ ⊢[PRAAx] integralRect p (clearPower p a (frameScale (pInvPow p a) B C D U m b r) m) m m := by
  unfold plane at x
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := x
  have bc := integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat p (pw p a) hp)
    (integralRect_matMul _ _ _ _ _ _ hp ib ic)
  have du := integralRect_matMul _ _ _ _ _ _ hp id iu
  unfold clearPower frameScale
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    ?_ (integralRect_matAdd _ _ _ _ _ hp bc du)
  exact matEq_trans (scaleMat_add _ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (clear_power_inverse a _ _ _ hp))

theorem frameScale_push_at (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) X Y m m) :
    Γ ⊢[PRAAx] modAt p k (fromScaledFrame p a B C D U m b r X)
      (fromScaledFrame p a B C D U m b r Y) m m :=
  leftAt hp (frameScale_integral a hp x) (rightAt_cleared hp eq (frameScale_clear_integral a hp x))

theorem frameScale_pull_at (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) X Y m m) :
    Γ ⊢[PRAAx] modAt p k (inScaledFrame p a B C D U m b r X)
      (inScaledFrame p a B C D U m b r Y) m m :=
  leftAt_cleared hp (frameScale_clear_integral a hp x) (rightAt hp eq (frameScale_integral a hp x))

#print axioms fromScaledFrame_inScaledFrame
#print axioms inScaledFrame_fromScaledFrame
#print axioms frameScale_clear_integral
#print axioms frameScale_push_at
#print axioms frameScale_pull_at

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
