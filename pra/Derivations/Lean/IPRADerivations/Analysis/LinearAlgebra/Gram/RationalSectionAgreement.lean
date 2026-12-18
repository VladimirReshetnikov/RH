import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobiRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIntersections
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelSections

/-! # Agreement on the orthogonal complement of a family of sections

The excluded sections span im E ∩ ker Tⱼ ∩ Vᗮ for all j in a finite list.
If two operators coincide on V, and their difference is given by pairing
with columns in im E ∩ ker Tⱼ for one j, they agree on the admissible inputs.
Neither the metric nor the frame V needs to be nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.RationalSectionAgreement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees kernel_zero)
open RationalKernelSections (sections subst_sections on_section)
open RationalLocalJacobiRetraction (orthogonal_symm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_self matSub_congr_matEq)
open RationalMetricPairing (matEq_of_matSub_zero)
open RationalSplitColumn (dual subst_dual)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V E T m k d h N i A R W X Y r t : PTm n}

/-- A matrix whose kernel is the common orthogonal complement of the sections. -/
def constraints (H V E T m k d h N : PTm n) :=
  dual H (sections E (dual H V m k) T m d k h N) m (N*d)

ipra_subst constraints [subst_dual,subst_sections]

theorem annihilates (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hi : Γ ⊢[PRAAx] lt i N)
    (img : Γ ⊢[PRAAx] matEq (matMul E X m d r) W m r)
    (test : Γ ⊢[PRAAx] matEq (matMul (entry T i) W h m r) (zeroMat h r) h r)
    (orth : Γ ⊢[PRAAx] matEq (matMul (dual H W m r) V r m k) (zeroMat r k) r k)
    (ok : Γ ⊢[PRAAx] matEq (matMul (constraints H V E T m k d h N) Y (N*d) m t)
      (zeroMat (N*d) t) (N*d) t) :
    Γ ⊢[PRAAx] matEq (matMul (dual H W m r) Y r m t) (zeroMat r t) r t :=
  orthogonal_symm _ _ _ _ _ _ sym (on_section (orthogonal_symm _ _ _ _ _ _ sym ok)
    hi img (orthogonal_symm _ _ _ _ _ _ sym orth) test)

theorem agrees_of_support (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (hi : Γ ⊢[PRAAx] lt i N)
    (img : Γ ⊢[PRAAx] matEq (matMul E X m d r) W m r)
    (test : Γ ⊢[PRAAx] matEq (matMul (entry T i) W h m r) (zeroMat h r) h r)
    (act : Γ ⊢[PRAAx] matEq (matMul A V r m k) (matMul R V r m k) r k)
    (diff : Γ ⊢[PRAAx] matEq (matSub A R r m) (dual H W m r) r m) :
    Γ ⊢[PRAAx] agrees A R (constraints H V E T m k d h N) r (N*d) m := by
  have split (Z s : PTm n) := matEq_trans (matMul_congr_left Z r m s (matEq_symm diff))
    (matMul_sub_left A R Z r m s)
  have orth := matEq_trans (split V k) (matEq_trans
    (matSub_congr_matEq act (matEq_refl _ _ _)) (matSub_self _ _ _))
  have z := annihilates sym hi img test orth (kernel_zero _ _ m)
  exact matEq_of_matSub_zero (matEq_trans (matEq_symm (split _ m)) z)

#print axioms annihilates
#print axioms agrees_of_support

end LeanProofs.IPRA.Analysis.RationalSectionAgreement
