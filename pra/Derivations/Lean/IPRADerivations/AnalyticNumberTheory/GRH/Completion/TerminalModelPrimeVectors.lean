import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorSize

/-! At each exceptional prime in a generated model one may choose a separate polynomial relation for the first orbit. No uniform choice of coefficients is required. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def relationAt (Ω : Set (Fm PTm 1)) (p A m : PTm 1) :=
  ∃ C : PTm 1, coefficients p scalarOne C m ∈ Ω ∧ vectorEquation C (lift A m) m ∈ Ω

theorem relation_iff (gen : Generated M x) (p A m : PTm 1) :
    vectorWitness p A m ∈ theory M x ↔ relationAt (theory M x) p A m := by
  rw [vectorWitness,ex_iff gen]
  simp only [Fm.subst_and,subst_coefficients,subst_vectorEquation,subst_lift,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,subst_scalarOne]
  exact Iff.rfl

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g v : PTm 2)

def regularAt (p : PTm 1) :=
  simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) p (var 0)
    (scalarAt (a.A r) (var 0)) (scalarAt a.degree (var 0))

theorem primes_iff (gen : Generated M x) (N : PTm 1) :
    vectorNeeded s P τ h r a g v N (var 0) ∈ theory M x ↔
    ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      regularAt s P τ h r a g v p ∈ theory M x ∨
      relationAt (theory M x) p (chargedAction s τ h r a p (var 0)) a.degree := by
  rw [vectorNeeded,all_iff gen]
  refine forall_congr' fun p => ?_
  simp only [Fm.subst_imp,neg,Fm.subst_bot,subst_lt,Fermat.subst_prime,subst_simple,
    subst_scalarAt,subst_vectorWitness,subst_chargedAction,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero,TerminalGainPrice.at_variable]
  rw [← relation_iff gen]
  simp only [regularAt,TerminalGainPrice.at_variable]
  constructor
  · intro H hi hp
    exact Classical.or_iff_not_imp_left.mpr (H hi hp)
  · intro H hi hp bad
    exact (H hi hp).resolve_left bad

#print axioms relation_iff
#print axioms primes_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
