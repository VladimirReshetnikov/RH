import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDigitOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountTests

/-! Ordered radix codes in the term model have a named separating digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {M : PRAModel} {x : M.V}

theorem tuple_digit_bound_mem (B w s : PTm 1) (hB : le one B ∈ theory M x) :
    lt (digit B w s) B ∈ theory M x := by
  have use := prepend hB (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use (tuple_digit_bound B w s (item use 0))

theorem tuple_digit_witness (B Q w v : PTm 1)
    (hB : le one B ∈ theory M x) (hw : lt w v ∈ theory M x)
    (hv : lt v (pw B Q) ∈ theory M x) :
    ∃ s : PTm 1, lt s Q ∈ theory M x ∧ lt (digit B w s) (digit B v s) ∈ theory M x := by
  have use := prepend hB (prepend hw (prepend hv (by simp [Uses] : Uses (theory M x) [])))
  have h := tuple_digit_order B Q w v (item use 0) (item use 1) (item use 2)
  exact ⟨tupleWitness B Q w v,close (maximal M x) use h.andE₁,close (maximal M x) use h.andE₂⟩

#print axioms tuple_digit_bound_mem
#print axioms tuple_digit_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
