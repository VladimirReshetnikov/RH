import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicCycles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceCycles

/-! # The ordinary conductor tables give a field and a marked trace order -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open PairedDiscriminants (TraceProgram)
open RationalMetricGraph.TraceOrder
open private p3 p5 p7 p11 from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_cycles (b : PTm n) : Γ ⊢[PRAAx] oddCycles b := by
  unfold oddCycles
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact cyclotomic_cycles (k := 10) (by decide) p11 (pw_zero _).eqSymm (by decide)
  · exact cyclotomic_cycles (k := 6) (by decide) p7 (pw_zero _).eqSymm (by decide)
  · exact cyclotomic_cycles (k := 4) (by decide) p5 (pw_zero _).eqSymm (by decide)
  · exact cyclotomic_cycles (k := 2) (e := b) (by decide) p3 (.eqRefl _) (by decide)

theorem tables_field (a b : PTm n) : Γ ⊢[PRAAx] (tables a b).field :=
  field_of_cycles a b (odd_cycles b)

theorem order_input (a b : PTm n) (prog : TraceProgram n) : Γ ⊢[PRAAx] data a b prog :=
  data_of_cycles a b prog (odd_cycles b)

#print axioms odd_cycles
#print axioms tables_field
#print axioms order_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
