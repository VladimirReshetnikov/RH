import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDegreeLower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDegreeProduct
import IPRADerivations.Foundations.GeneratedModels.HistogramFiberBound
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! # At most d nontrivial kernel factors above a prime

At every matching address the degree is at least p. The product
of those degrees divides p^d, so the histogram count is at most d. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (prime_congr)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count_of_fiber_dvd)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem Valid.degree_ge_modulus (h : b.Valid M x N) (hi : lt i N ∈ theory M x)
    (hp : prime (b.modulus i) ∈ theory M x) (large : le two (b.degree i) ∈ theory M x) :
    le (b.modulus i) (b.degree i) ∈ theory M x :=
  ipra_fact [ord := h.ord,a := h.ideal,hp,it := h.left_integral hi,large] =>
    kernel_degree_prime_lower_of_integer ord a hp it large

theorem Valid.modulus_count (h : b.Valid M x N) (hp : prime p ∈ theory M x)
    (hj : le j N ∈ theory M x)
    (low : ∀ i, lt i j ∈ theory M x → (b.modulus i ≐ p) ∈ theory M x → le two (b.degree i) ∈ theory M x) :
    le (LeanProofs.IPRA.Foundations.NaturalHistogram.count b.m j (var 0) p) b.d ∈ theory M x := by
  have div := h.degree_product_dvd (ipra_fact [hp] => le_of_lt hp.andE₁) hj
  refine count_of_fiber_dvd (ipra_fact [hp] => hp.andE₁) ?_ div
  intro i hi eq
  have inside := ipra_fact [hi,hj] => lt_of_lt_of_le hi hj
  have prime_i := ipra_fact [hp,eq] => prime_congr eq.eqSymm hp
  rw [degreeProgram_at]
  exact ipra_fact [eq,bound := h.degree_ge_modulus inside prime_i (low i hi eq)] =>
    le_congr eq (.eqRefl _) bound

#print axioms Valid.degree_ge_modulus
#print axioms Valid.modulus_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
