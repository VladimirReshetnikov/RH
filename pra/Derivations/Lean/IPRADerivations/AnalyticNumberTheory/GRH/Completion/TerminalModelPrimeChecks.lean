import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeDebit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCommon

/-! For the assigned prime tables, reduce the vector tests to one scalar comparison and integrality or a single local relation at each prime below the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (v : PTm 1)

theorem regular_iff (gen : Generated M x) (hm : le one a.degree ∈ theory M x) (p : PTm 1) :
    regularAt s P τ h r a (row s P one) (row s P v) p ∈ theory M x ↔
      integralMatrix p (a.A r) a.degree ∈ theory M x ∧
      zle (charge s P τ h r (a.auxiliary r) v p) (ZT.ofNat zero) ∈ theory M x := by
  unfold regularAt simple
  simp only [at_variable]
  have both (φ ψ : Fm PTm 1) :
      (φ ⋏ ψ) ∈ theory M x ↔ φ ∈ theory M x ∧ ψ ∈ theory M x := Iff.rfl
  rw [both,all_iff gen]
  refine and_congr Iff.rfl ?_
  have e (i : PTm 1) := debit_iff (M := M) (x := x) s P τ h r (a.auxiliary r) v i p
  simp only [Fm.subst_imp,subst_zle,subst_due,ZT.subst_ofNat,PTm.subst_zero,subst_lt,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  constructor
  · exact fun H => (e zero).mp (H zero hm)
  · exact fun H i _ => (e i).mpr H

def places (Ω : Set (Fm PTm 1)) (N : PTm 1) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    (integralMatrix p (a.A r) a.degree ∈ Ω ∧
      zle (charge s P τ h r (a.auxiliary r) v p) (ZT.ofNat zero) ∈ Ω) ∨
      relationAt Ω p (chargedAction s τ h r a p (var 0)) a.degree

theorem places_iff (gen : Generated M x) (hm : le one a.degree ∈ theory M x) (N : PTm 1) :
    vectorNeeded s P τ h r a (row s P one) (row s P v) N (var 0) ∈ theory M x ↔
      places s P τ h r a v (theory M x) N := by
  rw [primes_iff s P τ h r a _ _ gen]
  exact forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ =>
    or_congr (regular_iff s P τ h r a v gen hm p) Iff.rfl

open TerminalLatticeSample (fixed cutoff localCheck)

theorem local_of_places (d : TerminalTraceGram.Data 1) (L k u : PTm 1)
    (gen : Generated M x) (hm : le one d.degree ∈ theory M x)
    (checks : places s P τ h r (fixed d L r) d.columns (theory M x)
      (cutoff s P τ h k r (fixed d L r) (row s P one) (row s P d.columns))) :
    localCheck d L r s P τ h k (row s P one) (row s P d.columns) u ∈ theory M x :=
  Or.inl ((places_iff s P τ h r (fixed d L r) d.columns gen hm _).mpr checks)

#print axioms regular_iff
#print axioms places_iff
#print axioms local_of_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
