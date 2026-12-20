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
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff all_iff)
open TerminalRateAccount (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_variable)
open SignedGammaWindowSelection.Grid (subst_scalarAt)
open TerminalIndexSplit (chargedAction subst_chargedAction)
open TerminalStandardBasis (subst_simple)
open TerminalModelPrimes (charge regularAt regular_iff positive_iff integral_iff pole)
open Primes (prime)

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
  have e := regular_iff s P τ h r a v hm p
  rw [integral_iff] at e
  rw [positive_iff,← lattice_iff gen]
  simp only [regularAt,at_variable] at e ⊢
  refine imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr_left ?_))
  exact (not_congr e).trans (by tauto)

#print axioms lattice_iff
#print axioms needed_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
