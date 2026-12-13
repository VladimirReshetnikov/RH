import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableStandard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStablePlaces

/-! Read the coordinate prices and change-of-basis condition over the elements of a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

def prices (Ω : Set (Fm PTm 1)) (p a b U m : PTm 1) :=
  ∀ i j : PTm 1, lt i m ∈ Ω → lt j m ∈ Ω → price p a b (cell U i j) ∈ Ω

def adapted (Ω : Set (Fm PTm 1)) (p a b A m : PTm 1) :=
  ∃ B U : PTm 1, nonzero (determinant B m) ∈ Ω ∧ maps A B U m ∈ Ω ∧ prices Ω p a b U m

theorem prices_iff (gen : Generated M x) (p a b U m : PTm 1) :
    paid p a b U m ∈ theory M x ↔ prices (theory M x) p a b U m := by
  rw [paid,all_iff gen]
  have row (i : PTm 1) : line p a b U m i ∈ theory M x ↔
      ∀ j : PTm 1, lt j m ∈ theory M x → price p a b (cell U i j) ∈ theory M x := by
    rw [line,all_iff gen]
    simp only [Fm.subst_imp,subst_lt,subst_price,subst_cell,Syn.subst_var,
      Syn.subst_inst_shift,Syn.inst_zero]
    exact Iff.rfl
  simp only [Fm.subst_imp,subst_lt,subst_line,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact ⟨fun H i j hi hj => (row i).mp (H i hi) j hj,
    fun H i hi => (row i).mpr fun j hj => H i j hi hj⟩

theorem adapted_iff (gen : Generated M x) (p a b A m : PTm 1) :
    charts p a b A m ∈ theory M x ↔ adapted (theory M x) p a b A m := by
  rw [charts,ex_iff gen]
  simp only [subst_chart,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine exists_congr fun B => ?_
  rw [chart,ex_iff gen]
  simp only [subst_certificate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact exists_congr fun U => and_congr Iff.rfl (and_congr Iff.rfl (prices_iff gen p a b U m))

#print axioms prices_iff
#print axioms adapted_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
