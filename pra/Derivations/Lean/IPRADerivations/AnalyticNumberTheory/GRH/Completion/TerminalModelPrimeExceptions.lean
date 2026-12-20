import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeMatrixTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeChecks

/-! With the assigned rows, local relations are needed only at primes of positive debit or primes dividing denominators of entries of the corrected matrix. This characterizes the vector branch, leaving the alternative sparse test available. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open Primes (prime)
open TerminalIndexSplit (chargedAction)
open TerminalRateAccount (row)
open TerminalLatticeSample (fixed cutoff localCheck)

export LeanProofs.IPRA.Analysis.RationalPrimeMatrixTests (pole integral_iff)

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (v : PTm 1)

def exceptional (Ω : Set (Fm PTm 1)) (N : PTm 1) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    let e := charge s P τ h r (a.auxiliary r) v p
    (lt e.neg e.pos ∈ Ω ∨ pole Ω p (a.A r) a.degree) →
    relationAt Ω p (chargedAction s τ h r a p (var 0)) a.degree

theorem exceptions_iff (N : PTm 1) :
    places s P τ h r a v (theory M x) N ↔ exceptional s P τ h r a v (theory M x) N := by
  unfold places exceptional
  refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  dsimp only
  rw [positive_iff,integral_iff]
  tauto

variable (d : TerminalTraceGram.Data 1) (L k : PTm 1)

def relations (Ω : Set (Fm PTm 1)) :=
  let f := fixed d L r
  let N := cutoff s P τ h k r f (row s P one) (row s P d.columns)
  exceptional s P τ h r f d.columns Ω N

theorem vectors_iff (gen : Generated M x) (hm : le one d.degree ∈ theory M x) :
    TerminalLatticeSample.vectors d L r s P τ h k (row s P one) (row s P d.columns) ∈ theory M x ↔
    relations s P τ h r d L k (theory M x) :=
  (places_iff s P τ h r (fixed d L r) d.columns gen hm _).trans
    (exceptions_iff s P τ h r (fixed d L r) d.columns _)

theorem local_of_relations (u : PTm 1) (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (e : relations s P τ h r d L k (theory M x)) :
    localCheck d L r s P τ h k (row s P one) (row s P d.columns) u ∈ theory M x :=
  Or.inl ((vectors_iff s P τ h r d L k gen hm).mpr e)

#print axioms exceptions_iff
#print axioms vectors_iff
#print axioms local_of_relations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
