import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftComparisonGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Lift comparison from traces on two separate spaces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open RationalArithmetic (multiply)
open RationalCyclicAction (restricted sameTraces sameProjectedTraces determinant_of_traces restricted_traces)
open RationalLiftChainExchange renaming inst1 → readAt
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T H V b k i x : PTm n}
  {A S B : PTm 2} {d q : PTm 1}

theorem raw_of_traces
    (size : Γ ⊢[PRAAx] k ≐ readAt d x)
    (h : Γ ⊢[PRAAx] matEq (metricGram H V b k)
      (matMul (inst2 B i x) (scaleMat (multiply (inst2 A i x) (readAt q x)) T k k) k k k) k k)
    (e : Γ ⊢[PRAAx] sameTraces T (inst2 S i x) k) :
    Γ ⊢[PRAAx] rawGram A S B d q T H V b k i x :=
  .andI size (.andI h (determinant_of_traces e))

theorem raw_of_projected_traces {U P C L m U' P' C' L' m' : PTm n}
    (size : Γ ⊢[PRAAx] k ≐ readAt d x)
    (h : Γ ⊢[PRAAx] matEq (metricGram H V b k)
      (matMul (inst2 B i x) (scaleMat (multiply (inst2 A i x) (readAt q x)) T k k) k k k) k k)
    (left : Γ ⊢[PRAAx] restricted U P C L T m k)
    (right : Γ ⊢[PRAAx] restricted U' P' C' L' (inst2 S i x) m' k)
    (e : Γ ⊢[PRAAx] sameProjectedTraces U P m U' P' m' k) :
    Γ ⊢[PRAAx] rawGram A S B d q T H V b k i x :=
  raw_of_traces size h (restricted_traces left right e)

#print axioms raw_of_traces
#print axioms raw_of_projected_traces

end LeanProofs.IPRA.Analysis.RationalPulledMetric
