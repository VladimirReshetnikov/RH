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
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_variable)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexSplit (chargedAction subst_chargedAction vectorWitness)
open TerminalStandardBasis (simple subst_simple)
open TerminalStandardTail (valid)
open TerminalModelPrimes (charge regularAt regular_iff positive_iff integral_iff pole contributes support relation_iff)
open TerminalPrimeRecurrence (required residual choices check of_check inactive shallow bonus deep)
open TerminalLatticeSample (fixed cutoff)
open Primes (prime)
open TerminalIndexSplit (directPos directNeg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalWeightedOrbit (maps)

variable {Γ : List (Fm PTm 1)}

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
  constructor
  · intro hs p need bad a b fail
    have std := original_prices s τ h r f gen p need.1.2.1
    exact (basis_prices s τ h r f gen p need.1.2.1).mp
      (hs p need bad (not_not.mp (mt std.mp fail)))
  · intro hs p need bad Y poleAt
    have std := original_prices s τ h r f gen p need.1.2.1
    exact (basis_prices s τ h r f gen p need.1.2.1).mpr
      (hs p need bad fun clean => std.mpr clean poleAt)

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
