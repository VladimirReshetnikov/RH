import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableComparison

/-! Change the basis only when both the computed recurrence and the initial entry prices fail. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid)
open TerminalPrimeRecurrence (residual choices check)
open TerminalLatticeSample (fixed)
open TerminalIndexSplit (directPos directNeg)

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h k r : PTm 1) (d : TerminalTraceGram.Data 1) (L : PTm 1)

def adjustments (Ω : Set (Fm PTm 1)) :=
  let f := fixed d L r
  ∀ p : PTm 1, residual s P τ h k r d L Ω p → check s τ h r f p ∉ Ω →
    let a := directPos s τ h r p (var 0)
    let b := directNeg s r p (var 0)
    ¬ prices Ω p a b (f.A r) d.degree → adapted Ω p a b (f.A r) d.degree

theorem adjustments_iff (gen : Generated M x) :
    demands s P τ h k r d L (theory M x) ↔ adjustments s P τ h k r d L (theory M x) := by
  let f := fixed d L r
  refine forall_congr' fun p => imp_congr_right fun need => imp_congr_right fun _ => ?_
  have std := original_prices s τ h r f p need.1.2.1
  exact imp_congr (not_not.symm.trans (not_congr std)) (basis_prices s τ h r f gen p need.1.2.1)

theorem of_choices (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (old : choices s P τ h k r d L (theory M x)) :
    adjustments s P τ h k r d L (theory M x) :=
  (adjustments_iff s P τ h k r d L gen).mp (demands_of_choices s P τ h k r d L gen hm old)

theorem exact_test (gen : Generated M x)
    (ok : valid s (var 0) ∈ theory M x) (level : le s.far s.exceptionPrime ∈ theory M x)
    (hm : le one d.degree ∈ theory M x) :
    lattices s P τ h r (row s P one) (row s P d.columns) d L k ∈ theory M x ↔
      adjustments s P τ h k r d L (theory M x) := by
  rw [← adjustments_iff s P τ h k r d L gen]
  exact ⟨demands_of_lattices s P τ h k r d L gen hm,
    lattices_of_demands s P τ h k r d L gen ok level hm⟩

#print axioms adjustments_iff
#print axioms of_choices
#print axioms exact_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
