import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTablePartners
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDistinctPrimeKernels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors

/-! # Validating a list of prime kernels

Keep a new entry only when its kernel is not contained in an
earlier kernel over the same prime. This rule gives separation.
Local maximality supplies a partner at every address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

def MaximalBelow (b : ClassTable) (M : PRAModel) (x : M.V) : Prop :=
  ∀ p, prime p ∈ theory M x → le p b.v ∈ theory M x → MaximalAt M x b.E b.d p

structure PrimeList (b : ClassTable) (M : PRAModel) (x : M.V) (K : PTm 1) : Prop where
  modulus : ∀ t, lt t K ∈ theory M x → prime (b.modulus t) ∈ theory M x
  bound : ∀ t, lt t K ∈ theory M x → le (b.modulus t) b.v ∈ theory M x
  kernel : ∀ t, lt t K ∈ theory M x → PrimeKernel M x b.E b.d (b.modulus t) (b.left t)
  fresh : ∀ t i, lt t K ∈ theory M x → lt i t ∈ theory M x →
    (b.modulus t ≐ b.modulus i) ∈ theory M x →
    ¬ KernelLE M x b.E b.d (b.modulus t) (b.left t) (b.left i)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {K t : PTm 1}

theorem PrimeList.valid (l : b.PrimeList M x K) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x) :
    b.withPartners.Valid M x K := by
  refine ⟨ord,a,cap,?_,?_⟩
  · intro s hs
    have hp := l.modulus s hs
    have pos := ipra_fact [hp] => le_of_lt hp.andE₁
    exact partner_at ord pos (l.kernel s hs) (h _ hp (l.bound s hs))
  · intro s i hs hi
    have inside := ipra_fact [hi,hs] => lt_of_lt_of_le hi (le_of_lt hs)
    exact (l.kernel s hs).distinct (l.kernel i inside) ord (l.modulus s hs) (l.modulus i inside)
      (l.fresh s i hs hi)

#print axioms PrimeList.valid

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
