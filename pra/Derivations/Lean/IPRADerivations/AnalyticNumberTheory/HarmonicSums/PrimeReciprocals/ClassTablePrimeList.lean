import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeList
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeCover

/-! # From a covering list of prime kernels to the reciprocal sieve

Coverage now asks only for containment in a listed kernel at the
same prime. Both the second multiplier and the degree program are
computed. The same list may be shortened before assigning labels. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

def KernelCover (b : ClassTable) (M : PRAModel) (x : M.V) (K : PTm 1) : Prop :=
  ∀ p T, prime p ∈ theory M x → le p b.v ∈ theory M x → PrimeKernel M x b.E b.d p T →
    ∃ t, lt t K ∈ theory M x ∧ (b.modulus t ≐ p) ∈ theory M x ∧
      KernelLE M x b.E b.d p T (b.left t)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N J K r : PTm 1}
  {W : PTm 2} {act : PTm 3}

theorem PrimeList.cover (l : b.PrimeList M x K) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : b.MaximalBelow M x) (cover : b.KernelCover M x K) :
    b.withPartners.PrimeCover M x K := by
  intro p T hp high k
  obtain ⟨t,ht,eq,inc⟩ := cover p T hp high k
  have pos := ipra_fact [hp] => le_of_lt hp.andE₁
  obtain ⟨U,iu,key⟩ := k.replace ord pos (h p hp high) (l.kernel t ht).integral inc
  exact ⟨t,U,ht,eq,iu,key⟩

theorem PrimeList.sieve (l : b.PrimeList M x K) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x)
    (hv : le one b.v ∈ theory M x) (cover : b.KernelCover M x K)
    (length : le J K ∈ theory M x)
    (keep : ∀ t, lt t K ∈ theory M x → le (b.degree t) b.v ∈ theory M x → lt t J ∈ theory M x)
    (action : b.withPartners.LabelAction M x W N J r act) :
    LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.productTable M x b.degreeTail W
      (tableSizes b.E b.e b.d b.D b.v) (tableLabels b.E b.e b.d b.D b.v act)
      b.withPartners.tableProducts N J r b.limit b.count b.v zero := by
  refine (l.valid ord a cap h).primeSieve hv (l.cover ord h cover) length keep action ?_
  intro t ht
  have inside := ipra_fact [ht,length] => lt_of_lt_of_le ht length
  exact (l.kernel t inside).nonzero

#print axioms PrimeList.cover
#print axioms PrimeList.sieve

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
