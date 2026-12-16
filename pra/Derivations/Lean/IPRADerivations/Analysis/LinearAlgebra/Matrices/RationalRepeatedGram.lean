import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedFamilyBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiscardedTrace

/-! # A restricted second moment controls the original Gram error -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry
  matTrace_selfAdjoint_sq_eq_hsNormSq selfAdjoint_mul_adjoint_left selfAdjoint_id selfAdjoint_sub
  rectMetricAdjoint subst_rectMetricAdjoint)
open RationalMatrixFamilies (mass repeated_bound repeated_of_copies copies)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem near_of_copies {X V : PTm 2} {G H A m s N J x v b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le J N)
    (h : Γ ⊢[PRAAx] copies X V H (matSub (gramOp G H A m s) (identityMat s) s s) s J x v)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 12))) (mass X H H s N x))
      (natCode (J*s))) :
    Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b := by
  have nz := symmetric_positive_nonzero H s hs hp
  have sym := selfAdjoint_sub (selfAdjoint_mul_adjoint_left G H A m s gs hs nz) (selfAdjoint_id H s)
  have eq := matTrace_selfAdjoint_sq_eq_hsNormSq H _ s nz sym
  exact rationalLE_congr (multiply_congr (.eqRefl _) eq.eqSymm) (.eqRefl _)
    (repeated_bound hs hp hs hp pos hj (repeated_of_copies H h) bound)

theorem difference_copy {D B L K X s : PTm n}
    (err : Γ ⊢[PRAAx] matEq X (matSub D B s s) s s)
    (model : Γ ⊢[PRAAx] matEq B L s s)
    (factor : Γ ⊢[PRAAx] matEq D (matMul L K s s s) s s) :
    Γ ⊢[PRAAx] matEq X (matMul L (matSub K (identityMat s) s s) s s s) s s :=
  matEq_trans err (matEq_trans (matSub_congr_matEq factor
    (matEq_trans model (matEq_symm (matMul_id_right L s s)))) (matEq_symm (matMul_sub_right _ _ _ _ _ _)))

#print axioms near_of_copies

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
