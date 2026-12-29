import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneSurjectivity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum

/-! # Constant shear counts from local Sylvester solutions

Lift the label R, multiply by the first action W, and solve for
the scaled input H W R. Packing gives one point of the affine
fiber. Translation then counts it by the homogeneous fiber. -/

set_option autoImplicit false
set_option maxHeartbeats 982000
set_option maxRecDepth 21300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect matMul subst_matMul integralRect_matMul)
open RationalRadicalConjugacy (compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k H W T b r e A K m B C D U : PTm n}

theorem shearCount_of_onto (R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W b b) (it : Γ ⊢[PRAAx] integralRect p T r r)
    (onto : Γ ⊢[PRAAx] scaledOnto p k H W T b r) :
    Γ ⊢[PRAAx] shearCount p (pw p k) b r (localPack p k b b W) (localPack p k r r T) H R ≐
      homCount (pw p k) b r (localPack p k b b W) (localPack p k r r T) := by
  have sol := soluble_at onto (integralRect_matMul _ _ _ _ _ _ hp iw (integral_rationalLift p b r R hp))
  unfold soluble at sol
  ipra_rcases sol as ⟨z⟩ with [hp,hk,iw,it] using [Fermat.subst_prime,subst_integralRect,
    subst_solves,subst_matMul,subst_rationalLift,subst_localPack,subst_shearCount,subst_homCount,subst_ap2]
  exact shearCount_lift_modAt _ _ hp hk iw it z.andE₁ z.andE₂

theorem constantShearCounts_of_onto (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W b b) (it : Γ ⊢[PRAAx] integralRect p T r r)
    (onto : Γ ⊢[PRAAx] scaledOnto p k H W T b r) :
    Γ ⊢[PRAAx] constantShearCounts p (pw p k) b r (localPack p k b b W) (localPack p k r r T) H := by
  unfold constantShearCounts
  ipra_enter [_hr] with [hp,hk,iw,it,onto] using [Fermat.subst_prime,subst_integralRect,
    subst_scaledOnto,subst_size,subst_localPack,subst_shearCount,subst_homCount,subst_ap2]
  exact shearCount_of_onto _ hp hk iw it onto

theorem plane_shear_counts (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (all : Γ ⊢[PRAAx] allResponses p e k H A K m) :
    let W := localPack p k b b (compress C B K m b b)
    let T := localPack p k r r (compress U D K m r r)
    Γ ⊢[PRAAx] constantShearCounts p (pw p k) b r W T H := by
  have onto := scaled_onto hp ia ik f all
  unfold plane at f
  ipra_obtain ⟨ib,ic,id,iu,_rest⟩ := f
  exact constantShearCounts_of_onto hp hk (compress_integral hp ic ib ik)
    (compress_integral hp iu id ik) onto

#print axioms shearCount_of_onto
#print axioms constantShearCounts_of_onto
#print axioms plane_shear_counts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
