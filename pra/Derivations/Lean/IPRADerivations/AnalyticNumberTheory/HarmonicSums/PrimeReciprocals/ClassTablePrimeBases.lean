import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelMultiplicity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeList
import IPRADerivations.Foundations.GeneratedModels.HistogramFiberInclusion
import IPRADerivations.Foundations.GeneratedModels.HistogramProductMajorant
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.PrimePowerIndicator

/-! # Counting occurrences of a prime in the factor list

Use the padded least prime factor to handle arbitrary histogram
queries, including keys that never occur. The sieve encodes a
prime by subtracting two. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerIndicator (base base_prime base_divides)
open LeanProofs.IPRA.Foundations.NaturalHistogram (boundedCopies count_le_of_inclusion)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (prime_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)

def baseTail (b : ClassTable) : PTm 2 := monus b.m two

theorem baseTail_at (b : ClassTable) (i : PTm 1) :
    inst2 b.baseTail i (var 0) = monus (b.modulus i) two := by
  simp only [baseTail,modulus,inst2,PTm.subst_monus,InductTactics.subst_two]

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J K p i : PTm 1}

theorem PrimeList.modulus_count (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (cut : le J K ∈ theory M x) (p : PTm 1) :
    le (LeanProofs.IPRA.Foundations.NaturalHistogram.count b.m J (var 0) p) b.d ∈ theory M x := by
  have hp := of_derivation (M := M) (x := x) .nil (base_prime p)
  have bound := h.modulus_count hp cut fun i hi _ => h.degree_lower
    (ipra_fact [hi,cut] => lt_of_lt_of_le hi cut)
    (l.kernel i (ipra_fact [hi,cut] => lt_of_lt_of_le hi cut)).nonzero
  have inc : ∀ i, lt i J ∈ theory M x → (inst2 b.m i (var 0) ≐ p) ∈ theory M x →
      (inst2 b.m i (var 0) ≐ base p) ∈ theory M x := by
    intro i hi eq
    have inside := ipra_fact [hi,cut] => lt_of_lt_of_le hi cut
    ipra_derive [eq,hp,pr := l.modulus i inside]
    have pp := prime_congr eq pr
    exact eq.eqTrans (prime_eq_of_dvd pp hp.andE₁ (base_divides p pp.andE₁).andE₁).eqSymm
  exact ipra_fact [a := count_le_of_inclusion inc,bound] => le_trans a bound

theorem PrimeList.base_copies (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (cut : le J K ∈ theory M x) : boundedCopies M x b.baseTail b.v J (var 0) b.d := by
  constructor
  · intro i hi
    have inside := ipra_fact [hi,cut] => lt_of_lt_of_le hi cut
    rw [baseTail_at]
    exact ipra_fact [hp := l.modulus i inside,bound := l.bound i inside] =>
      lt_of_lt_of_le (Common.monus_succ_lt _ one hp.andE₁) bound
  · intro u _
    have inc : ∀ i, lt i J ∈ theory M x → (inst2 b.baseTail i (var 0) ≐ u) ∈ theory M x →
        (inst2 b.m i (var 0) ≐ u + two) ∈ theory M x := by
      intro i hi eq
      have inside := ipra_fact [hi,cut] => lt_of_lt_of_le hi cut
      rw [baseTail_at] at eq
      ipra_derive [eq,pr := l.modulus i inside]
      exact (eq_add_of_le pr.andE₁).eqTrans ((congrAdd (.eqRefl _) eq).eqTrans (add_comm _ _))
    exact ipra_fact [a := count_le_of_inclusion inc,bound := l.modulus_count h cut (u+two)] =>
      le_trans a bound

#print axioms baseTail_at
#print axioms PrimeList.modulus_count
#print axioms PrimeList.base_copies

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
