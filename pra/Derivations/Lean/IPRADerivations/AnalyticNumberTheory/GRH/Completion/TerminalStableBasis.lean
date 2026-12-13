import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableAdjustments

/-! Only a basis code needs to be chosen in the model. Its coordinate action and all the entry prices are then determined. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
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
open TerminalIndexSplit (directPos directNeg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalWeightedOrbit (maps)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def single (Ω : Set (Fm PTm 1)) (p a b A m : PTm 1) :=
  ∃ B : PTm 1, nonzero (determinant B m) ∈ Ω ∧ prices Ω p a b (action A B m) m

theorem single_iff (gen : Generated M x) (p a b A m : PTm 1) (hp : prime p ∈ theory M x) :
    adapted (theory M x) p a b A m ↔ single (theory M x) p a b A m := by
  rw [← adapted_iff gen,charts,ex_iff gen]
  simp only [subst_chart,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine exists_congr fun B => ?_
  have use := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have v := close (maximal M x) use (canonical_iff p a b A B m (item use 0))
  have w : chart p a b A B m ∈ theory M x ↔ fits p a b A B m ∈ theory M x := ⟨v.1,v.2⟩
  rw [w,← prices_iff gen]
  exact Iff.rfl

variable (s : SourceData) (P τ h k r : PTm 1) (d : TerminalTraceGram.Data 1) (L : PTm 1)

def changes (Ω : Set (Fm PTm 1)) :=
  let f := fixed d L r
  ∀ p : PTm 1, residual s P τ h k r d L Ω p → check s τ h r f p ∉ Ω →
    let a := directPos s τ h r p (var 0)
    let b := directNeg s r p (var 0)
    ¬ prices Ω p a b (f.A r) d.degree → single Ω p a b (f.A r) d.degree

theorem changes_iff (gen : Generated M x) :
    adjustments s P τ h k r d L (theory M x) ↔ changes s P τ h k r d L (theory M x) := by
  constructor
  · intro hs p need bad a b fail
    exact (single_iff gen p a b _ _ need.1.2.1).mp (hs p need bad fail)
  · intro hs p need bad a b fail
    exact (single_iff gen p a b _ _ need.1.2.1).mpr (hs p need bad fail)

#print axioms single_iff
#print axioms changes_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
