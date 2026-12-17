import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBoundedOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConnectedField

/-! # Order data of a connected trace algebra -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open PairedDiscriminants (TraceProgram)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantOrder (dual_bounds)
open RationalImageProjector (connected)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u C h X r d : PTm n}

theorem field_of_order (ok : Γ ⊢[PRAAx] boundedOrder E u C h X r d)
    (conn : Γ ⊢[PRAAx] connected E u h) : Γ ⊢[PRAAx] isRatField E u h := by
  unfold boundedOrder at ok
  ipra_rcases ok as ⟨_,star,_,_,_,w⟩
  have bounds := dual_bounds (basisTraceGram_symmetric _ _ _ _ star) w
  exact RationalImageProjector.field star bounds.andE₁ conn

namespace TraceOrder

variable {A : TraceOrder n} {f i : PTm n}

def install (A : TraceOrder n) (p : TraceProgram n) : TraceProgram n :=
  {p with E := A.E, a := A.a, C := A.C}

theorem order_data (p : TraceProgram n) (mark : Γ ⊢[PRAAx] A.marked i)
    (dim : Γ ⊢[PRAAx] A.dim ≐ two*f)
    (conn : Γ ⊢[PRAAx] connected A.E A.a (two*f)) :
    Γ ⊢[PRAAx] (A.install p).orderData f A.frame A.rows A.scale i := by
  have data := marked_at mark dim
  exact .andI (field_of_order data.andE₁ conn) data

#print axioms field_of_order
#print axioms order_data

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
