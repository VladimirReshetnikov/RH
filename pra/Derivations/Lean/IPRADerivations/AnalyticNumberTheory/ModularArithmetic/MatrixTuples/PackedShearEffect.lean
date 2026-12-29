import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMotion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneEffect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneDualEffect

/-! # Lifting a finite shear word together with its dual

One bounded affine equation supplies the numerator and the label
of the shear effect. Pairing the two actions to depth 2a+1 gives
the dual effect from the very same words. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt bound)
open RationalRadicalConjugacy (embed compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e m b r A B C D U K L R z : PTm n}

theorem frameMove_effect (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (f : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+one))))
    (move : Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z) :
    let X := embed B U (rationalLift (pw p (a+one)) b r z) m b r
    let Y := embed B U (rationalLift p b r R) m b r
    Γ ⊢[PRAAx] shearEffect p a one K X Y m := by
  refine shearEffect.of_plane hp f corner (integral_rationalLift p b r R hp) ?_
  unfold plane at f
  ipra_obtain ⟨ib,ic,id,iu,_⟩ := f
  exact solves_of_packed_shear (pw p a) R hp (le_add_left one a)
    (compress_integral hp ic ib ik) (compress_integral hp iu id ik)
    move.andE₂.andE₁ move.andE₂.andE₂

theorem frameMove_paired_effect (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (il : Γ ⊢[PRAAx] integralRect p L m m)
    (f : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+one))))
    (kl : Γ ⊢[PRAAx] modAt p (a+(a+one)) (matMul (GaussianRationalRowIndependence.transpose K m m) L m m m) (identityMat m) m m)
    (move : Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z) :
    let X := embed B U (rationalLift (pw p (a+one)) b r z) m b r
    let Y := embed B U (rationalLift p b r R) m b r
    Γ ⊢[PRAAx] shearEffect p a one K X Y m ⋏
      shearEffect p a one L (dualMove X m) (dualMove Y m) m := by
  have h := frameMove_effect hp ik f corner move
  exact .andI h (shearEffect.plane_dual hp (le_refl one) ik il f
    (integral_rationalLift _ _ _ _ hp) corner kl h)

#print axioms frameMove_effect
#print axioms frameMove_paired_effect

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
