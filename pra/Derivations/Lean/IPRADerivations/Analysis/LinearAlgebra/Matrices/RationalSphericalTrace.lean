import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceSymmetrization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraceCut

/-! # Recovering a coarse power trace from a self-adjoint cut test

The inclusion V and retraction L concern the coarse space. The product
of the averaging projector and the cut mark must be V P L, where P is
the mark on the coarse space. No commutation of the averaging projector
with the raising operator is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (projectedTrace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_mul_cyclic matTrace_congr_matEq)
open RationalMetricTraceInequalities (selfAdjoint powerTest subst_powerTest projectedTrace_of_powerTest)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S e c X Y m N H B P V L r K D Q W R s i : PTm n}

def powerLift (A Z m H B P V L r i : PTm n) :=
  matEq (matMul L V r m r) (identityMat r) r r ⋏
  matEq Z (matMul (matMul V P m r r) L m r m) m m ⋏
  matEq (matMul A V m m r) (matMul V (powerTest H B r i) m r r) m r

ipra_subst powerLift [subst_matEq,subst_matMul,subst_identityMat,subst_powerTest]

theorem powerLift_trace (h : Γ ⊢[PRAAx] powerLift A X m H B P V L r i) :
    Γ ⊢[PRAAx] matTrace (matMul X A m m m) m ≐
      matTrace (matMul (powerTest H B r i) P r r r) r := by
  ipra_obtain ⟨ret,mark,act⟩ := h
  let U := matMul (powerTest H B r i) P r r r
  have a : Γ ⊢[PRAAx] matEq (matMul A X m m m) (matMul (matMul V U m r r) L m r m) m m := by
    unfold U
    ipra_mat_mul [mark,act]
  exact ipra_chain [matTrace_mul_cyclic X A m m, matTrace_congr_matEq a,
    matTrace_mul_cyclic _ _ _ _, matTrace_congr_matEq (matMul_inverse_pair_left U r ret)]

theorem projectedTrace_of_cut
    (data : Γ ⊢[PRAAx] cutComparison G A T S e c X Y m N)
    (hs : Γ ⊢[PRAAx] symmetric H r) (hp : Γ ⊢[PRAAx] positivePivots H r)
    (ks : Γ ⊢[PRAAx] symmetric K s) (kp : Γ ⊢[PRAAx] positivePivots K s)
    (p : Γ ⊢[PRAAx] selfAdjoint H P r) (q : Γ ⊢[PRAAx] selfAdjoint K Q s)
    (u : Γ ⊢[PRAAx] powerLift A (matMul e X m m m) m H B P V L r i)
    (v : Γ ⊢[PRAAx] powerLift A (matMul e Y m m m) m K D Q W R s i) :
    Γ ⊢[PRAAx] projectedTrace B P r i ≐ projectedTrace D Q s i :=
  projectedTrace_of_powerTest hs hp ks kp p q
    (ipra_chain [← powerLift_trace u, trace_mean_of_mixed data, powerLift_trace v])

#print axioms powerLift_trace
#print axioms projectedTrace_of_cut

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
