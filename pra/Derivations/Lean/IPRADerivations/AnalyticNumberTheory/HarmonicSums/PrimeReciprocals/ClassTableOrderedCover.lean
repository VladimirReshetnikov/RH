import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderedPrimeList
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeList

/-! # Coverage and lengths of the ordered prime list -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}

theorem ordered_cover (ord : orderData b.E b.e b.d b.D ∈ theory M x) (B : PTm 1) :
    (b.orderedRows B).KernelCover M x (b.orderedCount B (succ two)) :=
  ((raw_candidates ord).blocks (rawCount_pos b) (b.rawRows.slots B) (b.rawCount * succ two)).cover
    ((raw_cover ord).scheduled_cover B (rawCount_pos b))

theorem ordered_cut (b : ClassTable) (B : PTm 1) :
    le (b.orderedCount B one) (b.orderedCount B two) ∈ theory M x :=
  orderedCount_mono b B (of_derivation .nil Common.one_le_two)

theorem ordered_length (b : ClassTable) (B : PTm 1) :
    le (b.orderedCount B two) (b.orderedCount B (succ two)) ∈ theory M x :=
  orderedCount_mono b B (of_derivation .nil (le_succ_self two))

theorem ordered_inside (ht : lt t (b.orderedCount B two) ∈ theory M x) :
    lt t (b.orderedCount B (succ two)) ∈ theory M x :=
  ipra_fact [ht,len := ordered_length b B] => lt_of_lt_of_le ht len

#print axioms ordered_cover
#print axioms ordered_cut
#print axioms ordered_length
#print axioms ordered_inside

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
