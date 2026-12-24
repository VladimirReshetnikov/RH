import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeBases

/-! # At most d factors of any given degree

Each degree is a nontrivial divisor of a power of the modulus.
Its least prime factor recovers that modulus, so the count of a
given degree is bounded by the count at a single prime. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerIndicator (base)
open LeanProofs.IPRA.Foundations.NaturalHistogram (boundedCopies count_le_of_inclusion)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerIndicator (base_of_dvd_power)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J K p i : PTm 1}

theorem PrimeList.degree_large (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (hi : lt i K ∈ theory M x) : le two (b.degree i) ∈ theory M x :=
  h.degree_lower hi (l.kernel i hi).nonzero

theorem PrimeList.modulus_of_degree (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (hi : lt i K ∈ theory M x) (u : PTm 1) (hit : (inst2 b.degreeTail i (var 0) ≐ u) ∈ theory M x) :
    (b.modulus i ≐ base (u + two)) ∈ theory M x := by
  rw [degreeTail_at] at hit
  ipra_derive [ord := h.ord,a := h.ideal,it := (l.kernel i hi).integral,
    hp := l.modulus i hi,large := l.degree_large h hi,hit]
  have eq := (eq_add_of_le large).eqTrans ((congrAdd (.eqRefl _) hit).eqTrans (add_comm _ _))
  have div := kernel_divides_power ord a it (le_of_lt hp.andE₁)
  exact (base_of_dvd_power _ _ _ hp (le_congr (.eqRefl _) eq large) (dvd_congr_left eq div)).eqSymm

theorem PrimeList.degree_count (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (cut : le J K ∈ theory M x) (u : PTm 1) :
    le (LeanProofs.IPRA.Foundations.NaturalHistogram.count b.degreeTail J (var 0) u) b.d ∈ theory M x := by
  have inc : ∀ i, lt i J ∈ theory M x → (inst2 b.degreeTail i (var 0) ≐ u) ∈ theory M x →
      (inst2 b.m i (var 0) ≐ base (u + two)) ∈ theory M x := by
    intro i hi
    exact l.modulus_of_degree h (ipra_fact [hi,cut] => lt_of_lt_of_le hi cut) u
  exact ipra_fact [a := count_le_of_inclusion inc,m := l.modulus_count h cut (base (u + two))] =>
    le_trans a m

theorem PrimeList.degree_copies (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (cut : le J K ∈ theory M x) (fit : ∀ i, lt i J ∈ theory M x → le (b.degree i) b.v ∈ theory M x) :
    boundedCopies M x b.degreeTail b.v J (var 0) b.d := by
  refine ⟨?_,fun u _ => l.degree_count h cut u⟩
  intro i hi
  have inside := ipra_fact [hi,cut] => lt_of_lt_of_le hi cut
  rw [degreeTail_at]
  exact ipra_fact [large := l.degree_large h inside,bound := fit i hi] =>
    lt_of_lt_of_le (Common.monus_succ_lt _ one large) bound

#print axioms PrimeList.degree_large
#print axioms PrimeList.modulus_of_degree
#print axioms PrimeList.degree_count
#print axioms PrimeList.degree_copies

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
