import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Additive cancellation for a quadratic change of coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}

open RationalMatrixTraceAndProjectors (matAdd_cancel_right matAdd_exchange)

theorem exchange (A B C D b t : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B b t) (matAdd C D b t) b t)
      (matAdd (matAdd A C b t) (matAdd B D b t) b t) b t :=
  matAdd_exchange A B C D b t

theorem cancel_right (h : Γ ⊢[PRAAx] matEq (matAdd A S b t) (matAdd B S b t) b t) :
    Γ ⊢[PRAAx] matEq A B b t :=
  matAdd_cancel_right h

/-- The two linear changes restore the loss in the quadratic term
whenever their subtracted parts sum to the quadratic correction. -/
theorem restore (X A B C D : PTm n) (h : Γ ⊢[PRAAx] matEq (matAdd B D t t) S t t) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd (matSub A B t t) (matSub C D t t) t t)
      (matSub (matSub X A t t) (matSub C S t t) t t) t t) X t t := by
  ipra_mat_expr [matEq_symm h]

#print axioms restore

end LeanProofs.IPRA.Analysis.RationalSplitColumn
