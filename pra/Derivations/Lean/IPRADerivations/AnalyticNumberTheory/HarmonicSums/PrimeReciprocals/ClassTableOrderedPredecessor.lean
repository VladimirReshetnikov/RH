import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePredecessor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedSieve
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeMultiplicity

/-! # Descent by factors through the computed degree cutoff

The shorter list still covers every nonunit row. A predecessor
therefore uses only factors for which the label action is known. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1}

def Predecessors (b : ClassTable) (M : PRAModel) (x : M.V) (J : PTm 1) : Prop :=
  ∀ l, lt l b.count ∈ theory M x → (l ≐ zero) ∉ theory M x →
    ∃ t s, lt t J ∈ theory M x ∧ lt s l ∈ theory M x ∧ (b.mul t s ≐ l) ∈ theory M x

theorem ordered_predecessors (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x) (B : PTm 1) :
    (b.orderedRows B).withPartners.Predecessors M x (b.orderedCount B two) := by
  have l := ordered_list ord B
  have full := ordered_valid ord a cap h B
  have cover := full.covers ((l.cover ord h (ordered_cover ord B)).residues ord)
  have cut : (b.orderedRows B).withPartners.Covers M x (b.orderedCount B two) :=
    cover.cut full (fun _ ht => (ordered_fit_iff ord ht).mpr)
  intro i hi ne
  exact (full.prefix (ordered_length b B)).predecessor cut
    (fun ht => l.degree_large full (ordered_inside ht)) hi ne

#print axioms ordered_predecessors

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
