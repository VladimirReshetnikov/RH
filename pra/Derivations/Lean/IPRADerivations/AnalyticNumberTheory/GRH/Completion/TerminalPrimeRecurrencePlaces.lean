import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeExceptions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceWorst
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeSupport

/-! Supply all local probes by checking one integer divisibility at each required prime. At any individual prime a relation chosen in the model can also discharge the same obligation. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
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

def required (Ω : Set (Fm PTm 1)) (p : PTm 1) :=
  let a := fixed d L r
  let z := charge s P τ h r (a.auxiliary r) d.columns p
  lt p (cutoff s P τ h k r a (row s P one) (row s P d.columns)) ∈ Ω ∧ prime p ∈ Ω ∧
    ((lt z.neg z.pos ∈ Ω ∧ contributes s Ω p) ∨ pole Ω p (a.A r) d.degree)

def checks (Ω : Set (Fm PTm 1)) :=
  ∀ p : PTm 1, required s P τ h k r d L Ω p → check s τ h r (fixed d L r) p ∈ Ω

theorem local_of_choices (u : PTm 1) (gen : Generated M x)
    (validAt : valid s (var 0) ∈ theory M x) (hm : le one d.degree ∈ theory M x)
    (hs : ∀ p : PTm 1, required s P τ h k r d L (theory M x) p →
      check s τ h r (fixed d L r) p ∈ theory M x ∨
      relationAt (theory M x) p (chargedAction s τ h r (fixed d L r) p (var 0)) d.degree) :
    localCheck d L r s P τ h k (row s P one) (row s P d.columns) u ∈ theory M x := by
  refine local_of_relations s P τ h r d L k u gen hm ?_
  intro p hi hp z exceptional
  have need : required s P τ h k r d L (theory M x) p := by
    refine ⟨hi,hp,?_⟩
    rcases exceptional with e | bad
    · exact Or.inl ⟨e,support s validAt P τ h r ((fixed d L r).auxiliary r) d.columns p hp e⟩
    · exact Or.inr bad
  rcases hs p need with paid | manual
  · have use := ipra_uses [paid, hm, hp]
    exact (relation_iff gen _ _ _).mp (of_derivation use
      (of_check s τ h r (fixed d L r) p (item use 2) (item use 1) (item use 0)))
  · exact manual

theorem local_of_checks (u : PTm 1) (gen : Generated M x)
    (validAt : valid s (var 0) ∈ theory M x) (hm : le one d.degree ∈ theory M x)
    (hs : checks s P τ h k r d L (theory M x)) :
    localCheck d L r s P τ h k (row s P one) (row s P d.columns) u ∈ theory M x :=
  local_of_choices s P τ h k r d L u gen validAt hm fun p hp => Or.inl (hs p hp)

#print axioms local_of_choices
#print axioms local_of_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
