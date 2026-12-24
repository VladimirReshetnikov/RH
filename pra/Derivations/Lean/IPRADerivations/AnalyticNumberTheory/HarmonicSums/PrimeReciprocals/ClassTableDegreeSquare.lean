import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticSelection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDegreeLower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeMultiplicity

/-! # The quadratic bound for factors of higher degree

A nontrivial divisor of a power of p is at least p. Once the
factor of degree one is excluded, its exponent is at least two. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (divisor_of_power)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {K i B : PTm 1}

theorem PrimeList.modulus_le_degree (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (hi : lt i K ∈ theory M x) : le (b.modulus i) (b.degree i) ∈ theory M x := by
  ipra_derive [ord := h.ord,a := h.ideal,it := (l.kernel i hi).integral,
    hp := l.modulus i hi,large := l.degree_large h hi]
  exact kernel_degree_prime_lower_of_integer ord a hp it large

theorem PrimeList.degree_square (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (hi : lt i K ∈ theory M x) (ne : (b.degree i ≐ b.modulus i) ∉ theory M x) :
    le (b.modulus i * b.modulus i) (b.degree i) ∈ theory M x := by
  ipra_derive [ord := h.ord,a := h.ideal,it := (l.kernel i hi).integral,
    hp := l.modulus i hi,low := l.modulus_le_degree h hi,diff := mem_neg_iff.mpr ne]
  have pos := le_of_lt hp.andE₁
  have power := (divisor_of_power hp (kernel_divides_power ord a it pos)).andE₁
  ipra_cases (lt_or_le one (val (b.modulus i) (b.degree i))) as [big,small]
    with [pos,power,low,diff]
  · exact le_congr (Common.pw_two _) power.eqSymm (pw_le_pw_exp pos big)
  · have upper := le_congr power.eqSymm (pw_one _) (pw_le_pw_exp pos small)
    exact .botE _ (diff.impE (le_antisymm upper low))

theorem PrimeList.degree_admissible (l : b.PrimeList M x K) (h : b.withPartners.Valid M x K)
    (hi : lt i K ∈ theory M x)
    (off : le B (inst2 b.baseTail i (var 0)) ∈ theory M x → (b.degree i ≐ b.modulus i) ∉ theory M x) :
    ReciprocalSquareProduct.admissible M x B (inst2 b.baseTail i (var 0))
      (inst2 b.degreeTail i (var 0)) := by
  constructor
  · rw [baseTail_at,degreeTail_at]
    ipra_derive [low := l.modulus_le_degree h hi]
    exact Order.monus_le_of_le_add (le_trans low (Common.le_add_monus _ _))
  · intro high
    rw [baseTail_at,degreeTail_at]
    ipra_derive [hp := l.modulus i hi,large := l.degree_large h hi,
      square := l.degree_square h hi (off high)]
    have p : _ ⊢[PRAAx] b.modulus i ≐ succ (succ (monus (b.modulus i) two)) :=
      (eq_add_of_le hp.andE₁).eqTrans (by ipra_ring)
    exact le_congr (congrMul p p) ((eq_add_of_le large).eqTrans (by ipra_ring)) square

#print axioms PrimeList.modulus_le_degree
#print axioms PrimeList.degree_square
#print axioms PrimeList.degree_admissible

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
