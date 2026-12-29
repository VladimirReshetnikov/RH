import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Power traces under a change of basis

An invertible intertwiner realizes the second action as a restriction
of the first to the whole space. Its projector is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B V W m : PTm n}

theorem trace_intertwine (j : PTm n)
    (link : Γ ⊢[PRAAx] matEq (matMul A V m m m) (matMul V B m m m) m m)
    (vw : Γ ⊢[PRAAx] matEq (matMul V W m m m) (identityMat m) m m)
    (wv : Γ ⊢[PRAAx] matEq (matMul W V m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matTrace (power A m j) m ≐ matTrace (power B m j) m := by
  have r : Γ ⊢[PRAAx] restricted A (identityMat m) V W B m m :=
    .andI link (.andI wv vw)
  exact (matTrace_congr_matEq (matMul_id_right (power A m j) m m)).eqSymm.eqTrans
    (restricted_trace j r)

theorem sameTraces_intertwine
    (link : Γ ⊢[PRAAx] matEq (matMul A V m m m) (matMul V B m m m) m m)
    (vw : Γ ⊢[PRAAx] matEq (matMul V W m m m) (identityMat m) m m)
    (wv : Γ ⊢[PRAAx] matEq (matMul W V m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] sameTraces A B m := by
  unfold sameTraces
  ipra_enter [_hi] with [link,vw,wv] using [subst_matEq,subst_matMul,subst_identityMat,
    subst_rationalEq,subst_matTrace,subst_power]
  exact rationalEq_of_eq (trace_intertwine _ link vw wv)

#print axioms trace_intertwine
#print axioms sameTraces_intertwine

end LeanProofs.IPRA.Analysis.RationalCyclicAction
