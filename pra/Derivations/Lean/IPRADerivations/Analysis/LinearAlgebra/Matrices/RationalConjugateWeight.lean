import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralCharacter

/-! # Trace weights under conjugation

When O commutes with A, cycling A past the trace weight exposes B A.
A left inverse B suffices and O need not be a projector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {O A B m : PTm n}

namespace RationalMatrixTraceAndProjectors

theorem trace_conjugate_of_commute {X Y : PTm n}
    (comm : Γ ⊢[PRAAx] matEq (matMul O A m m m) (matMul A O m m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B A m m m) (identityMat m) m m)
    (conj : Γ ⊢[PRAAx] matEq Y (matMul (matMul A X m m m) B m m m) m m) :
    Γ ⊢[PRAAx] matTrace (matMul O Y m m m) m ≐ matTrace (matMul O X m m m) m := by
  have h := matEq_trans conj (matMul_assoc A X B m m m m)
  refine (matTrace_congr_matEq (matMul_congr_right O m m m h)).eqTrans ?_
  refine (trace_mul_cyclic_of_commute _ comm).eqTrans (matTrace_congr_matEq ?_)
  ipra_mat_mul [inv]

#print axioms trace_conjugate_of_commute

end RationalMatrixTraceAndProjectors

namespace RationalIntegralProjection

theorem traceWeights_conjugate {T : PTm 2} {N x i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (comm : Γ ⊢[PRAAx] matEq (matMul O A m m m) (matMul A O m m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B A m m m) (identityMat m) m m)
    (conj : Γ ⊢[PRAAx] matEq (inst2 T j x)
      (matMul (matMul A (inst2 T i x) m m m) B m m m) m m) :
    Γ ⊢[PRAAx] entry (traceWeights T O m N x) j ≐ entry (traceWeights T O m N x) i :=
  (traceWeights_at T O m x hj).eqTrans
    ((RationalMatrixTraceAndProjectors.trace_conjugate_of_commute comm inv conj).eqTrans
      (traceWeights_at T O m x hi).eqSymm)

#print axioms traceWeights_conjugate

end RationalIntegralProjection

end LeanProofs.IPRA.Analysis
