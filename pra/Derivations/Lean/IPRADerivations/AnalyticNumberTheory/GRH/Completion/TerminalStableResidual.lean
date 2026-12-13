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

variable {Γ : List (Fm PTm 1)}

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
  have use := prepend v <| prepend hm <| prepend hp (by simp [Uses] : Uses (theory M x) [])
  apply (lattice_iff gen _ _ _).mp
  apply close (maximal M x) use
  have bind := of_vector s τ h r a p (var 0) (item use 2)
  rw [at_variable] at bind
  exact bind (item use 1) (item use 0)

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
