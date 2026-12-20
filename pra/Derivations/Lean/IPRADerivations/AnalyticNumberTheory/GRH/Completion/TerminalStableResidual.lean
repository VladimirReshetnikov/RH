import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableModel

/-! A basis is needed only where the scalar recurrence test fails and the charged matrix has a pole. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (row)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalIndexSplit (chargedAction vectorWitness)
open TerminalModelPrimes (pole relation_iff)
open TerminalPrimeRecurrence (residual choices check)
open TerminalLatticeSample (fixed)
open Primes (prime)

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h k r : PTm 1) (d : TerminalTraceGram.Data 1) (L : PTm 1)

def demands (Ω : Set (Fm PTm 1)) :=
  let a := fixed d L r
  ∀ p : PTm 1, residual s P τ h k r d L Ω p → check s τ h r a p ∉ Ω →
    let Y := chargedAction s τ h r a p (var 0)
    pole Ω p Y d.degree → latticeAt Ω p Y d.degree

theorem of_relation (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (p : PTm 1) (hp : prime p ∈ theory M x)
    (v : vectorWitness p (chargedAction s τ h r (fixed d L r) p (var 0)) d.degree ∈ theory M x) :
    latticeAt (theory M x) p (chargedAction s τ h r (fixed d L r) p (var 0)) d.degree := by
  let a := fixed d L r
  have use := ipra_uses [hp, hm, v]
  apply (lattice_iff gen _ _ _).mp
  apply of_derivation use
  have bind := of_vector s τ h r a p (var 0) (item use 0)
  rw [at_variable] at bind
  exact bind (item use 1) (item use 2)

theorem demands_of_choices (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (old : choices s P τ h k r d L (theory M x)) :
    demands s P τ h k r d L (theory M x) := by
  intro p need bad Y _
  exact of_relation s τ h r d L gen hm p need.1.2.1
    ((relation_iff gen _ _ _).mpr ((old p need).resolve_left bad))

theorem demands_of_lattices (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (hs : lattices s P τ h r (row s P one) (row s P d.columns) d L k ∈ theory M x) :
    demands s P τ h k r d L (theory M x) := by
  intro p need _ Y _
  exact (needed_iff s P τ h r (fixed d L r) d.columns gen hm _).mp hs p
    need.1.1 need.1.2.1 (need.1.2.2.imp_left And.left)

#print axioms of_relation
#print axioms demands_of_choices
#print axioms demands_of_lattices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
