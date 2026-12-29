import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanPowerLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComparison

/-! # Recovering a power lift from two compressed matrices

The shift identity makes the mean commute with both the tested operator
and the mark. Hence reading their actions in the coarse coordinates
determines their restrictions to the image of the mean. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (commutes commute_of_shift commute_mul flip)
open RationalDivision (positive_nonzero)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S e c X V L H B P m d i : PTm n}

theorem mean_intertwine
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m)
    (xe : Γ ⊢[PRAAx] commutes X e m)
    (b : Γ ⊢[PRAAx] matEq (matMul L (matMul X V m m d) d m d) B d d) :
    Γ ⊢[PRAAx] matEq (matMul X V m m d) (matMul V B m d d) m d := by
  have fix := matEq_trans (matMul_congr_left V m m d (matEq_symm vl))
    (matMul_inverse_pair_right V m lv)
  exact matEq_trans (matEq_symm (RationalInvariantSubspace.intertwine vl fix (flip xe)))
    (matMul_congr_right V m d d b)

theorem powerLift_of_compression
    (sys : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (mark : Γ ⊢[PRAAx] cutMark A T S X m)
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m)
    (act : Γ ⊢[PRAAx] matEq (matMul L (matMul A V m m d) d m d) (powerTest H B d i) d d)
    (sel : Γ ⊢[PRAAx] matEq (matMul L (matMul X V m m d) d m d) P d d) :
    Γ ⊢[PRAAx] powerLift A (matMul e X m m m) m H B P V L d i := by
  ipra_obtain ⟨_,_,_,ta,sa,hc,_,ts⟩ := sys
  ipra_obtain ⟨_,_,xt,xs⟩ := mark
  have nz := positive_nonzero hc
  have ae := flip (commute_of_shift nz (commute_mul (flip ta) (flip sa)) ts)
  have xe := flip (commute_of_shift nz (commute_mul xt xs) ts)
  exact powerLift_of_mean lv vl (mean_intertwine lv vl ae act) (mean_intertwine lv vl xe sel) xe

#print axioms mean_intertwine
#print axioms powerLift_of_compression

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
