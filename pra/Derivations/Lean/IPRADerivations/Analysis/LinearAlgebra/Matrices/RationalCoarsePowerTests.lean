import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSphericalTrace

/-! # A separate self-adjoint cut witness for each coarse power

The two coarse generators may be arbitrary rational matrices.
Only the marks on the coarse spaces must be self-adjoint. Inside
iPRA each index can have its own witness for the common cut test. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (projectedTrace subst_projectedTrace sameProjectedTraces power_zero)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq subst_matTrace)
open RationalMetricTraceInequalities (selfAdjoint subst_selfAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {G T S e c X Y m N H B P V L r K D Q W R s i k : PTm n}

def coarseTest (G T S e c X Y m N H B P V L r K D Q W R s i : PTm n) :=
  Fm.ex (cutComparison (Syn.shift G) (var 0) (Syn.shift T) (Syn.shift S) (Syn.shift e)
    (Syn.shift c) (Syn.shift X) (Syn.shift Y) (Syn.shift m) (Syn.shift N) ⋏
    powerLift (var 0) (matMul (Syn.shift e) (Syn.shift X) (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift H)
      (Syn.shift B) (Syn.shift P) (Syn.shift V) (Syn.shift L) (Syn.shift r) (Syn.shift i) ⋏
    powerLift (var 0) (matMul (Syn.shift e) (Syn.shift Y) (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift K)
      (Syn.shift D) (Syn.shift Q) (Syn.shift W) (Syn.shift R) (Syn.shift s) (Syn.shift i))

def coarseTests (G T S e c X Y m N H B P V L r K D Q W R s k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    coarseTest (Syn.shift G) (Syn.shift T) (Syn.shift S) (Syn.shift e) (Syn.shift c)
      (Syn.shift X) (Syn.shift Y) (Syn.shift m) (Syn.shift N) (Syn.shift H) (Syn.shift B)
      (Syn.shift P) (Syn.shift V) (Syn.shift L) (Syn.shift r) (Syn.shift K) (Syn.shift D)
      (Syn.shift Q) (Syn.shift W) (Syn.shift R) (Syn.shift s) (var 0))

ipra_subst coarseTest [Syn.subst_shift,Syn.shift_subst,subst_cutComparison,subst_powerLift,subst_matMul]
ipra_subst coarseTests [Syn.subst_shift,Syn.shift_subst,subst_coarseTest]

theorem coarseTest_intro {A : PTm n}
    (data : Γ ⊢[PRAAx] cutComparison G A T S e c X Y m N)
    (u : Γ ⊢[PRAAx] powerLift A (matMul e X m m m) m H B P V L r i)
    (v : Γ ⊢[PRAAx] powerLift A (matMul e Y m m m) m K D Q W R s i) :
    Γ ⊢[PRAAx] coarseTest G T S e c X Y m N H B P V L r K D Q W R s i := by
  unfold coarseTest
  ipra_witness A using [subst_cutComparison,subst_powerLift,subst_matMul]
  exact .andI data (.andI u v)

theorem coarseTests_at
    (tests : Γ ⊢[PRAAx] coarseTests G T S e c X Y m N H B P V L r K D Q W R s k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] coarseTest G T S e c X Y m N H B P V L r K D Q W R s i := by
  ipra_elim tests at i with [hi] using [coarseTests,subst_coarseTest]

theorem trace_of_coarseTest
    (hs : Γ ⊢[PRAAx] symmetric H r) (hp : Γ ⊢[PRAAx] positivePivots H r)
    (ks : Γ ⊢[PRAAx] symmetric K s) (kp : Γ ⊢[PRAAx] positivePivots K s)
    (p : Γ ⊢[PRAAx] selfAdjoint H P r) (q : Γ ⊢[PRAAx] selfAdjoint K Q s)
    (test : Γ ⊢[PRAAx] coarseTest G T S e c X Y m N H B P V L r K D Q W R s i) :
    Γ ⊢[PRAAx] projectedTrace B P r i ≐ projectedTrace D Q s i := by
  unfold coarseTest at test
  ipra_rcases test as ⟨witness⟩ with [hs,hp,ks,kp,p,q] using
    [subst_symmetric,subst_positivePivots,subst_selfAdjoint,subst_projectedTrace,subst_matMul]
  ipra_obtain ⟨data,u,v⟩ := witness
  exact projectedTrace_of_cut data hs hp ks kp p q u v

theorem traces_of_coarseTests
    (hs : Γ ⊢[PRAAx] symmetric H r) (hp : Γ ⊢[PRAAx] positivePivots H r)
    (ks : Γ ⊢[PRAAx] symmetric K s) (kp : Γ ⊢[PRAAx] positivePivots K s)
    (p : Γ ⊢[PRAAx] selfAdjoint H P r) (q : Γ ⊢[PRAAx] selfAdjoint K Q s)
    (tests : Γ ⊢[PRAAx] coarseTests G T S e c X Y m N H B P V L r K D Q W R s k) :
    Γ ⊢[PRAAx] matTrace P r ≐ matTrace Q s ⋏ sameProjectedTraces B P r D Q s k := by
  refine .andI ?_ ?_
  · have e := trace_of_coarseTest hs hp ks kp p q (coarseTests_at tests (zero_le _))
    unfold projectedTrace at e
    ipra_rw* [power_zero] at e using [subst_matTrace,subst_matMul]
    exact ipra_chain [← matTrace_congr_matEq (matMul_id_left _ _ _), e,
      matTrace_congr_matEq (matMul_id_left _ _ _)]
  · unfold sameProjectedTraces
    ipra_enter [hi] with [hs,hp,ks,kp,p,q,tests] using [subst_symmetric,subst_positivePivots,
      subst_selfAdjoint,subst_projectedTrace,subst_rationalEq,subst_coarseTests]
    exact rationalEq_of_eq (trace_of_coarseTest hs hp ks kp p q (coarseTests_at tests hi))

#print axioms coarseTest_intro
#print axioms coarseTests_at
#print axioms trace_of_coarseTest
#print axioms traces_of_coarseTests

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
