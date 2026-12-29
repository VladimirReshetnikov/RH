import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveTraces

/-! # Mixed trace tests

Recover the constant column on the original m-dimensional space.
This keeps the required number of positive T powers at m² even
when the next comparison takes place on the tensor square. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (power subst_power sameProjectedTraces subst_sameProjectedTraces
  projected_at projectedTrace trace_code_eq trace_eq_of_square_tests)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T B P Q m i j N K : PTm n}

def mixedTests (A T P Q m N K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    sameProjectedTraces (Syn.shift T)
      (matMul (Syn.shift P) (power (Syn.shift A) (Syn.shift m) (var 0)) (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift T)
      (matMul (Syn.shift Q) (power (Syn.shift A) (Syn.shift m) (var 0)) (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift K))

ipra_subst mixedTests [Syn.subst_shift,Syn.shift_subst,subst_sameProjectedTraces,subst_matMul,subst_power]

theorem mixedTests_at (h : Γ ⊢[PRAAx] mixedTests A T P Q m N K) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sameProjectedTraces T (matMul P (power A m i) m m m) m
      T (matMul Q (power A m i) m m m) m K := by
  ipra_elim h at i with [hi] using [mixedTests,subst_sameProjectedTraces,subst_matMul,subst_power]

theorem mixedTests_constant
    (inv : Γ ⊢[PRAAx] matEq (matMul T B m m m) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] mixedTests A T P Q m N (m*m)) :
    Γ ⊢[PRAAx] sameMoments A P Q m N := by
  unfold sameMoments
  ipra_enter [hi] with [inv,h] using
    [subst_moment,subst_matEq,subst_matMul,subst_identityMat,subst_mixedTests,PTm.subst_mul]
  exact trace_eq_of_square_tests inv (mixedTests_at h hi)

theorem moment_shift (A T P m i j : PTm n) :
    Γ ⊢[PRAAx] moment A (matMul (power T m j) P m m m) m i ≐
      projectedTrace T (matMul P (power A m i) m m m) m j :=
  matTrace_congr_matEq (matMul_assoc _ _ _ _ _ _ _)

theorem mixedTests_positive (h : Γ ⊢[PRAAx] mixedTests A T P Q m N K)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] sameMoments A (matMul (power T m (succ j)) P m m m)
      (matMul (power T m (succ j)) Q m m m) m N := by
  unfold sameMoments
  ipra_enter [hi] with [h,hj] using [subst_moment,subst_matMul,subst_power,subst_mixedTests]
  have e := trace_code_eq (projected_at (mixedTests_at h hi) hj)
  exact (moment_shift _ _ _ _ _ _).eqTrans (e.eqTrans (moment_shift _ _ _ _ _ _).eqSymm)

#print axioms mixedTests_at
#print axioms mixedTests_constant
#print axioms moment_shift
#print axioms mixedTests_positive

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
