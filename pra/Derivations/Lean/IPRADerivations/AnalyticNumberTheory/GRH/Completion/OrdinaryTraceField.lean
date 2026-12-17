import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceOrder

/-! # Isolate the remaining field condition in the ordinary trace tables -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PairedDiscriminants (TraceProgram)
open RationalImageProjector (connected field_connected)
open RationalMetricGraph.TraceOrder
open SpreadNeighborOrdinaryConductor (conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
theorem quadratic_field :
    let A := quadratic (n := n)
    Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField A.E A.a two :=
  RationalQuadratic.field (c := num 2310) (d := num 9239) (x := one) (y := num 9)
    (z := num 21) (t := num 64) quadratic_valid

def noSplitting (a b : PTm n) :=
  let A := tables a b
  connected A.E A.a (two * phi (conductor (succ a) b))

def data (a b : PTm n) (p : TraceProgram n) :=
  let A := tables a b
  (A.install p).orderData (phi (conductor (succ a) b)) A.frame A.rows A.scale (unitColumn a b)

theorem of_connected (a b : PTm n) (p : TraceProgram n)
    (ok : Γ ⊢[PRAAx] noSplitting a b) : Γ ⊢[PRAAx] data a b p :=
  order_data p (marked_tables a b) (dimension a b) ok

theorem of_data (a b : PTm n) (p : TraceProgram n)
    (ok : Γ ⊢[PRAAx] data a b p) : Γ ⊢[PRAAx] noSplitting a b :=
  field_connected ok.andE₁

#print axioms quadratic_field
#print axioms of_connected
#print axioms of_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
