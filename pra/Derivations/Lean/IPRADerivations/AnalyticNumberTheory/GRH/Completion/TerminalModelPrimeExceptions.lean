import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimePoles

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
open TerminalModelInstances (ex_iff all_iff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Primes (prime)
open TerminalIndexSplit (vectorNeeded vectorWitness subst_vectorWitness chargedAction subst_chargedAction)
open TerminalLatticeCyclic (vectorEquation subst_vectorEquation)
open TerminalIndexedMatrix (lift subst_lift)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalStandardBasis (simple subst_simple)
open TerminalIndexTable (table)
open TerminalEffectivePrice (due subst_due)
open RationalDeterminantPrimeIntegral (integralMatrix)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexEffective (request)
open TerminalRateAccount (row)
open TerminalContext (close Uses)
open TerminalModelGuard (maximal)
open TerminalGainPrice (at_variable)
open RationalDeterminantPrimeIntegral (integralRow integral subst_integralRow subst_integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalSupMetric (denominatorOf)
open TerminalLatticeSample (fixed cutoff localCheck)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (v : PTm 1)

def exceptional (Ω : Set (Fm PTm 1)) (N : PTm 1) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    let e := charge s P τ h r (a.auxiliary r) v p
    (lt e.neg e.pos ∈ Ω ∨ pole Ω p (a.A r) a.degree) →
    relationAt Ω p (chargedAction s τ h r a p (var 0)) a.degree

theorem exceptions_iff (gen : Generated M x) (N : PTm 1) :
    places s P τ h r a v (theory M x) N ↔ exceptional s P τ h r a v (theory M x) N := by
  unfold places exceptional
  refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  dsimp only
  rw [positive_iff,integral_iff gen]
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
    (exceptions_iff s P τ h r (fixed d L r) d.columns gen _)

theorem local_of_relations (u : PTm 1) (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (e : relations s P τ h r d L k (theory M x)) :
    localCheck d L r s P τ h k (row s P one) (row s P d.columns) u ∈ theory M x :=
  Or.inl ((vectors_iff s P τ h r d L k gen hm).mpr e)

#print axioms exceptions_iff
#print axioms vectors_iff
#print axioms local_of_relations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
