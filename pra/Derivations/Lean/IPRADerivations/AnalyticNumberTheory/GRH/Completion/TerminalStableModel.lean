import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableConjugate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceResidual

/-! Characterize the local lattice test in a generated model by two basis codes at each exceptional prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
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

def latticeAt (Ω : Set (Fm PTm 1)) (p Y m : PTm 1) :=
  ∃ B U : PTm 1, preserves p Y B U m ∈ Ω

theorem lattice_iff (gen : Generated M x) (p Y m : PTm 1) :
    admits p Y m ∈ theory M x ↔ latticeAt (theory M x) p Y m := by
  rw [admits,ex_iff gen]
  simp only [subst_invariant,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine exists_congr fun B => ?_
  rw [invariant,ex_iff gen]
  simp only [subst_preserves,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (v : PTm 1)

theorem needed_iff (gen : Generated M x) (hm : le one a.degree ∈ theory M x) (N : PTm 1) :
    needed s P τ h r a (row s P one) (row s P v) N (var 0) ∈ theory M x ↔
      ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
        let e := charge s P τ h r (a.auxiliary r) v p
        (lt e.neg e.pos ∈ theory M x ∨ pole (theory M x) p (a.A r) a.degree) →
        latticeAt (theory M x) p (chargedAction s τ h r a p (var 0)) a.degree := by
  rw [needed,all_iff gen]
  refine forall_congr' fun p => ?_
  simp only [Fm.subst_imp,neg,Fm.subst_bot,subst_lt,Fermat.subst_prime,subst_simple,
    subst_scalarAt,subst_admits,subst_chargedAction,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  have e := regular_iff s P τ h r a v gen hm p
  rw [integral_iff gen] at e
  rw [positive_iff,← lattice_iff gen]
  simp only [regularAt,at_variable] at e ⊢
  constructor
  · intro H hi hp bad
    apply H hi hp
    intro g
    exact bad.elim (fun no => no (e.mp g).2) (e.mp g).1
  · intro H hi hp bad
    refine H hi hp ?_
    by_cases b : pole (theory M x) p (a.A r) a.degree
    · exact Or.inr b
    exact Or.inl (fun q => bad (e.mpr ⟨b,q⟩))

#print axioms lattice_iff
#print axioms needed_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
