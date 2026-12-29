import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSphericalTrace

/-! # Lifting a coarse test through a mean

In a direct sum, the inclusion V may land in just one summand.
Only the marked part of the mean has to agree with V L there. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V L A X e H B P m d i : PTm n}

theorem powerLift_of_marked_mean
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (xvl : Γ ⊢[PRAAx] matEq (matMul X (matMul V L m d m) m m m) (matMul X e m m m) m m)
    (av : Γ ⊢[PRAAx] matEq (matMul A V m m d) (matMul V (powerTest H B d i) m d d) m d)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V m m d) (matMul V P m d d) m d)
    (xe : Γ ⊢[PRAAx] commutes X e m) :
    Γ ⊢[PRAAx] powerLift A (matMul e X m m m) m H B P V L d i := by
  refine .andI lv (.andI ?_ av)
  exact ipra_chain matEq_trans with matEq_symm [
    ← xe, ← xvl, ← matMul_assoc X V L m m d m, matMul_congr_left L m d m xv]

theorem powerLift_of_mean
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m)
    (av : Γ ⊢[PRAAx] matEq (matMul A V m m d) (matMul V (powerTest H B d i) m d d) m d)
    (xv : Γ ⊢[PRAAx] matEq (matMul X V m m d) (matMul V P m d d) m d)
    (xe : Γ ⊢[PRAAx] commutes X e m) :
    Γ ⊢[PRAAx] powerLift A (matMul e X m m m) m H B P V L d i :=
  powerLift_of_marked_mean lv (matMul_congr_right X m m m vl) av xv xe

#print axioms powerLift_of_marked_mean
#print axioms powerLift_of_mean

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
