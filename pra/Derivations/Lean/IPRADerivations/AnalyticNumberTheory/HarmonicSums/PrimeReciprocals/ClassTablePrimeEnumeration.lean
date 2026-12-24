import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeAddressCover
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeList

/-! # Running the reciprocal sieve with the computed prime list

The full list retains all degrees. Its length, multipliers,
moduli and partners are determined by the order and cutoff.
The caller supplies the action on labels. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N r : PTm 1} {W : PTm 2} {act : PTm 3}

theorem primeRows_cover (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    b.primeRows.KernelCover M x b.primeCount :=
  (raw_candidates ord).cover (raw_cover ord)

theorem enumerated_sieve (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x)
    (hv : le one b.v ∈ theory M x)
    (action : b.primeRows.withPartners.LabelAction M x W N b.primeCount r act) :
    LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.productTable M x b.primeRows.degreeTail W
      (tableSizes b.E b.e b.d b.D b.v) (tableLabels b.E b.e b.d b.D b.v act)
      b.primeRows.withPartners.tableProducts N b.primeCount r b.limit b.count b.v zero := by
  refine (primeRows_list ord).sieve ord a cap h hv (primeRows_cover ord) ?_ (fun _ ht _ => ht) action
  ipra_derive []
  exact le_refl _

#print axioms primeRows_cover
#print axioms enumerated_sieve

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
