import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanCompression

/-! # All marked power traces from one compression

The generator K and the mark X preserve the mean. Read both matrices
in the coarse coordinates once. Intertwining then determines every
power trace, with no relation required between the two metrics. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (commutes projectedTrace power power_intertwine)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic matTrace_congr_matEq)
open RationalMetricTraceInequalities (powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K e X m B P V L d : PTm n}

def meanRestriction (K e X m B P V L d : PTm n) :=
  matEq (matMul L V d m d) (identityMat d) d d ⋏
  matEq (matMul V L m d m) e m m ⋏
  matEq (matMul L (matMul K V m m d) d m d) B d d ⋏
  matEq (matMul L (matMul X V m m d) d m d) P d d

ipra_subst meanRestriction [subst_matEq,subst_matMul,subst_identityMat]

theorem projectedTrace_of_mean (i : PTm n)
    (ke : Γ ⊢[PRAAx] commutes K e m) (xe : Γ ⊢[PRAAx] commutes X e m)
    (h : Γ ⊢[PRAAx] meanRestriction K e X m B P V L d) :
    Γ ⊢[PRAAx] projectedTrace K (matMul e X m m m) m i ≐ projectedTrace B P d i := by
  ipra_obtain ⟨lv,vl,k,x⟩ := h
  have kv := power_intertwine i (mean_intertwine lv vl ke k)
  have xv := mean_intertwine lv vl xe x
  let U := matMul (power B d i) P d d d
  have mark : Γ ⊢[PRAAx] matEq (matMul e X m m m) (matMul (matMul V P m d d) L m d m) m m :=
    ipra_chain matEq_trans with matEq_symm [← xe, ← matMul_congr_right X m m m vl,
      ← matMul_assoc X V L m m d m, matMul_congr_left L m d m xv]
  have a : Γ ⊢[PRAAx] matEq (matMul (power K m i) (matMul e X m m m) m m m)
      (matMul (matMul V U m d d) L m d m) m m := by
    unfold U
    ipra_mat_mul [mark,kv]
  exact ipra_chain [matTrace_congr_matEq a, matTrace_mul_cyclic _ _ _ _,
    matTrace_congr_matEq (matMul_inverse_pair_left U d lv)]

theorem powerLift_identity (G K X m i : PTm n) :
    Γ ⊢[PRAAx] powerLift (powerTest G K m i) X m G K X (identityMat m) (identityMat m) m i := by
  refine .andI (matMul_id_left _ _ _) (.andI ?_ ?_)
  · exact matEq_symm (matEq_trans (matMul_id_right _ _ _) (matMul_id_left _ _ _))
  · exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _))

#print axioms projectedTrace_of_mean
#print axioms powerLift_identity

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
