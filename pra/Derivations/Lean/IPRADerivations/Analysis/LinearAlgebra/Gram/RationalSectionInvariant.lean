import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionAgreement

/-! # Projection against a stable test space

For a self-adjoint map P fixing V and preserving im E and ker Tⱼ,
the rows dual to im E ∩ ker Tⱼ give the same values before and after
applying P to an admissible input. Only the one test j is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalSectionAgreement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalInnerInverse (agrees)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_self
  matSub_congr_matEq transpose_matSub)
open RationalSplitColumn (dual)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V E T m k d h N i P W X Z r F L : PTm n}

theorem dual_action (W r : PTm n)
    (adj : Γ ⊢[PRAAx] matEq (matMul H P m m m) (matMul (transpose P m m) H m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (dual H W m r) P r m m) (dual H (matMul P W m m r) m r) r m :=
  matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ r m m adj)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matMul_congr_left H r m m (matEq_symm (transpose_matMul P W m m r)))))

theorem dual_agrees (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (adj : Γ ⊢[PRAAx] matEq (matMul H P m m m) (matMul (transpose P m m) H m m m) m m)
    (fix : Γ ⊢[PRAAx] matEq (matMul P V m m k) V m k)
    (hi : Γ ⊢[PRAAx] lt i N)
    (img : Γ ⊢[PRAAx] matEq (matMul E X m d r) W m r)
    (test : Γ ⊢[PRAAx] matEq (matMul (entry T i) W h m r) (zeroMat h r) h r)
    (img' : Γ ⊢[PRAAx] matEq (matMul E Z m d r) (matMul P W m m r) m r)
    (test' : Γ ⊢[PRAAx] matEq (matMul (entry T i) (matMul P W m m r) h m r)
      (zeroMat h r) h r) :
    Γ ⊢[PRAAx] agrees (matMul (dual H W m r) P r m m) (dual H W m r)
      (constraints H V E T m k d h N) r (N*d) m := by
  have range := matEq_trans (matMul_sub_right E Z X m d r) (matSub_congr_matEq img' img)
  have ker := matEq_trans (matMul_sub_right (entry T i) _ _ h m r) (matEq_trans
    (matSub_congr_matEq test' test) (matSub_self _ h r))
  refine agrees_of_support sym hi range ker (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matMul_congr_right _ r m k fix)) ?_
  exact matEq_trans (matSub_congr_matEq (dual_action W r adj) (matEq_refl _ r m))
    (matEq_symm (matEq_trans (matMul_congr_left H r m m (transpose_matSub _ _ m r))
      (matMul_sub_left _ _ H r m m)))

theorem stable_dual_agrees (sym : Γ ⊢[PRAAx] matEq (transpose H m m) H m m)
    (adj : Γ ⊢[PRAAx] matEq (matMul H P m m m) (matMul (transpose P m m) H m m m) m m)
    (fix : Γ ⊢[PRAAx] matEq (matMul P V m m k) V m k)
    (hi : Γ ⊢[PRAAx] lt i N)
    (img : Γ ⊢[PRAAx] matEq (matMul E X m d r) W m r)
    (test : Γ ⊢[PRAAx] matEq (matMul (entry T i) W h m r) (zeroMat h r) h r)
    (image_stable : Γ ⊢[PRAAx] matEq (matMul P E m m d) (matMul E F m d d) m d)
    (kernel_stable : Γ ⊢[PRAAx] matEq (matMul (entry T i) P h m m)
      (matMul L (entry T i) h h m) h m) :
    Γ ⊢[PRAAx] agrees (matMul (dual H W m r) P r m m) (dual H W m r)
      (constraints H V E T m k d h N) r (N*d) m := by
  refine dual_agrees (Z := matMul F X d d r) sym adj fix hi img test ?_ ?_
  · exact matEq_trans (matEq_symm (matMul_assoc E F X m d d r))
      (matEq_trans (matMul_congr_left X m d r (matEq_symm image_stable))
        (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right P m m r img)))
  · exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left W h m r kernel_stable)
        (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans
          (matMul_congr_right L h h r test) (matMul_zero_right h h r L))))

#print axioms dual_agrees
#print axioms stable_dual_agrees

end LeanProofs.IPRA.Analysis.RationalSectionAgreement
