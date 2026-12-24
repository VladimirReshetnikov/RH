import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicCycles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceCycles

/-! # The ordinary conductor tables give a field and a marked trace order -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open PairedDiscriminants (TraceProgram)
open RationalMetricGraph.TraceOrder
open private p3 p5 p7 p11 from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_cycles (b : PTm n) : Γ ⊢[PRAAx] oddCycles b := by
  unfold oddCycles
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact prime_cycles p11 (num_le (a := 2) (b := 10) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  · exact prime_cycles p7 (num_le (a := 2) (b := 6) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  · exact prime_cycles p5 (num_le (a := 2) (b := 4) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  · exact prime_cycles (e := b) p3 (le_refl two) (.eqRefl _) (.eqRefl _)

theorem tables_field (a b : PTm n) : Γ ⊢[PRAAx] (tables a b).field :=
  field_of_cycles a b (odd_cycles b)

theorem order_input (a b : PTm n) (prog : TraceProgram n) : Γ ⊢[PRAAx] data a b prog :=
  data_of_cycles a b prog (odd_cycles b)

#print axioms odd_cycles
#print axioms tables_field
#print axioms order_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
