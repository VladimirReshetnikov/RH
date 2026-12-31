import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowEnergy
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables

/-! # A valid trace order controls its dual coordinate vectors -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric subst_basisTraceGram)
open RationalDeterminantOrder (dual_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_dual (A : TraceOrder n) (h : PTm n)
    (data : Γ ⊢[PRAAx] A.valid) (dim : Γ ⊢[PRAAx] A.dim ≐ h) :
    Γ ⊢[PRAAx] unitDual (basisTraceGram A.E A.C h) h := by
  ipra_rw [← dim] using [subst_unitDual,subst_basisTraceGram]
  unfold valid boundedOrder at data
  ipra_rcases data as ⟨_,star,_,_,_,witness⟩
  have sym := basisTraceGram_symmetric _ _ _ _ star
  exact .andI sym (dual_bounds sym witness)

#print axioms unit_dual

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
