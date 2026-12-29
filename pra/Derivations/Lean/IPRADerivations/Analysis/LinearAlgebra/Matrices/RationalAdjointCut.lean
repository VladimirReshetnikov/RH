import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointMixedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedCutDeterminant

/-! # One family of tests for a scaled adjoint pair

When the marks are self-adjoint and the backward action is a
common scalar times the adjoint of the forward action, the forward
tests alone give the full cut comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalMetricTraceInequalities (selfAdjoint scaledAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S e c P Q m N δ : PTm n}

theorem cutComparison_of_adjoint (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (p : Γ ⊢[PRAAx] cutMark A T S P m) (q : Γ ⊢[PRAAx] cutMark A T S Q m)
    (hp : Γ ⊢[PRAAx] selfAdjoint G P m) (hq : Γ ⊢[PRAAx] selfAdjoint G Q m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (t : Γ ⊢[PRAAx] mixedTests A T P Q m N (m*m)) :
    Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N := by
  ipra_obtain ⟨gs,gp,ha,_⟩ := h
  have s := mixedTests_adjoint gs gp ha hp hq p.andE₂.andE₁ q.andE₂.andE₁ adj t
  exact ipra_and [h,p,q,b,t,s]

#print axioms cutComparison_of_adjoint

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
