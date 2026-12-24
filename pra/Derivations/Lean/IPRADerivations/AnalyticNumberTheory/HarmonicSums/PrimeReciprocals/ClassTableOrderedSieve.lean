import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCover

/-! # The reciprocal sieve at both computed cutoffs -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (productTable)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}
variable {r : PTm 1} {W : PTm 2} {act : PTm 3}

theorem ordered_valid (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x) (B : PTm 1) :
    (b.orderedRows B).withPartners.Valid M x (b.orderedCount B (succ two)) :=
  (ordered_list ord B).valid ord a cap h

theorem ordered_sieve (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x) (hv : le one b.v ∈ theory M x)
    (action : (b.orderedRows B).withPartners.LabelAction M x W
      (b.orderedCount B one) (b.orderedCount B two) r act) :
    productTable M x (b.orderedRows B).degreeTail W
      (tableSizes b.E b.e b.d b.D b.v) (tableLabels b.E b.e b.d b.D b.v act)
      (b.orderedRows B).withPartners.tableProducts (b.orderedCount B one) (b.orderedCount B two)
      r b.limit b.count b.v zero :=
  (ordered_list ord B).sieve ord a cap h hv (ordered_cover ord B) (ordered_length b B)
    (fun _ ht => (ordered_fit_iff ord ht).mpr) action

#print axioms ordered_valid
#print axioms ordered_sieve

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
