import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledOrbitSum

/-! # Telescoping the scaled orbit sum

The endpoint terms cancel when the terminal power is the scalar r^i.
The columns of the sum then solve P X = r X. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalCyclicAction (power subst_power power_zero power_succ scale_power_succ)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_cancel_right)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_step (P d r i : PTm n)
    (ih : Γ ⊢[PRAAx] matEq
      (matAdd (matMul P (scaledOrbit P d r i) d d d)
        (scaleMat (natCode (pw r i)) (identityMat d) d d) d d)
      (matAdd (scaleMat (natCode r) (scaledOrbit P d r i) d d) (power P d i) d d) d d) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul P (scaledOrbit P d r (succ i)) d d d)
        (scaleMat (natCode (pw r (succ i))) (identityMat d) d d) d d)
      (matAdd (scaleMat (natCode r) (scaledOrbit P d r (succ i)) d d)
        (power P d (succ i)) d d) d d := by
  ipra_rw* [scaledOrbit_succ,power_succ] using [subst_matEq,subst_matAdd,subst_matMul,subst_scaleMat]
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scale_power_succ _ _ _ _ _)) ?_
  refine matEq_trans ?_ (matAdd_congr_matEq
    (scaleMat_congr_matEq (rationalEq_refl _) ih) (matEq_refl _ _ _))
  ipra_mat_expr

theorem scaledOrbit_shift (P d r i : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul P (scaledOrbit P d r i) d d d)
        (scaleMat (natCode (pw r i)) (identityMat d) d d) d d)
      (matAdd (scaleMat (natCode r) (scaledOrbit P d r i) d d) (power P d i) d d) d d := by
  ipra_binduct i using [subst_matEq,subst_matAdd,subst_matMul,subst_scaledOrbit,subst_scaleMat,
    subst_natCode,pw,subst_identityMat,subst_power]
  · ipra_rw* [scaledOrbit_zero,power_zero,pw_zero] using
      [subst_matEq,subst_matAdd,subst_matMul,subst_scaleMat,subst_natCode]
    refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_one _ _ _)) ?_
    ipra_mat_expr
  · ipra_step [ih]
    exact shift_step _ _ _ _ ih

theorem scaledOrbit_eigen {P d r i : PTm n}
    (per : Γ ⊢[PRAAx] matEq (power P d i)
      (scaleMat (natCode (pw r i)) (identityMat d) d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul P (scaledOrbit P d r i) d d d)
      (scaleMat (natCode r) (scaledOrbit P d r i) d d) d d :=
  matAdd_cancel_right (matEq_trans (scaledOrbit_shift P d r i)
    (matAdd_congr_matEq (matEq_refl _ _ _) per))

#print axioms scaledOrbit_shift
#print axioms scaledOrbit_eigen

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
