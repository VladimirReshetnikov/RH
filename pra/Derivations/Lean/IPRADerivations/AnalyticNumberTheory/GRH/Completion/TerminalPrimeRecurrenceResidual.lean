import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceShallow

/-! Separate contributing primes from simultaneous poles of the corrected action and the computed recurrence. At a simultaneous pole retain only the powers exceeding the index and level allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open Primes (prime)
open TerminalModelPrimes (positive_iff pole contributes support relations local_of_relations relationAt relation_iff)
open TerminalLatticeSample (fixed cutoff localCheck fieldInput)
open TerminalTraceGram (Data)
open TerminalIndexSplit (chargedAction)
open TerminalStandardTail (valid)
open TerminalRateAccount (row)
open TerminalModelPrimes (charge)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h k r : PTm 1) (d : Data 1) (L : PTm 1)

def residual (Ω : Set (Fm PTm 1)) (p : PTm 1) :=
  required s P τ h k r d L Ω p ∧
    (contributes s Ω p ∨ deep s τ h r (fixed d L r) p (bonus s p) ∈ Ω)

def choices (Ω : Set (Fm PTm 1)) :=
  ∀ p : PTm 1, residual s P τ h k r d L Ω p →
    check s τ h r (fixed d L r) p ∈ Ω ∨
    relationAt Ω p (chargedAction s τ h r (fixed d L r) p (var 0)) d.degree

theorem local_of_residual (u : PTm 1) (gen : Generated M x)
    (ok : valid s (var 0) ∈ theory M x) (level : le s.far s.exceptionPrime ∈ theory M x)
    (hm : le one d.degree ∈ theory M x) (hs : choices s P τ h k r d L (theory M x)) :
    localCheck d L r s P τ h k (row s P one) (row s P d.columns) u ∈ theory M x := by
  refine local_of_choices s P τ h k r d L u gen ok hm ?_
  intro p need
  by_cases src : contributes s (theory M x) p
  · exact hs p ⟨need,Or.inl src⟩
  by_cases bad : deep s τ h r (fixed d L r) p (bonus s p) ∈ theory M x
  · exact hs p ⟨need,Or.inr bad⟩
  have clean : neg (deep s τ h r (fixed d L r) p (bonus s p)) ∈ theory M x := bad
  have free := inactive s p gen ok need.2.1 src
  have use := prepend clean <| prepend free <| prepend level <| prepend ok <|
    prepend need.2.1 (by simp [Uses] : Uses (theory M x) [])
  exact Or.inl (close (maximal M x) use (shallow s p τ h r (fixed d L r)
    (item use 4) (item use 3) (item use 2) (item use 1) (item use 0)))

#print axioms local_of_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
