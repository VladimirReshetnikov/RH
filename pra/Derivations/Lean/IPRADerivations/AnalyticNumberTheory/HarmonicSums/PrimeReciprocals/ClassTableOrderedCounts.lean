import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCover
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeMultiplicity

/-! # Multiplicity bounds for the sieve prefix

Use the same addresses for counting prime bases and degrees,
including entries above the first cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.NaturalHistogram (boundedCopies)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}

theorem ordered_degree_copies (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : (b.orderedRows B).withPartners.Valid M x (b.orderedCount B (succ two))) :
    boundedCopies M x (b.orderedRows B).degreeTail b.v (b.orderedCount B two) (var 0) b.d :=
  (ordered_list ord B).degree_copies h (ordered_length b B)
    (fun _ ht => (ordered_fit_iff ord (ordered_inside ht)).mp ht)

theorem ordered_base_copies (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : (b.orderedRows B).withPartners.Valid M x (b.orderedCount B (succ two))) :
    boundedCopies M x (b.orderedRows B).baseTail b.v (b.orderedCount B two) (var 0) b.d :=
  (ordered_list ord B).base_copies h (ordered_length b B)

#print axioms ordered_degree_copies
#print axioms ordered_base_copies

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
