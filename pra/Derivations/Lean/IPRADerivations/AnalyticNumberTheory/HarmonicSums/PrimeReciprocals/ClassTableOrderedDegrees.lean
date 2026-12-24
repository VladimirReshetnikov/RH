import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCover
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeMultiplicity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! # Decoded degrees of the two sieve prefixes

The initial degrees are primes at most the requested bound.
All degrees in the longer prefix fit the sieve. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory
open Valuation (prime_congr)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}

theorem ordered_degree (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : (b.orderedRows B).withPartners.Valid M x (b.orderedCount B (succ two)))
    (ht : lt t (b.orderedCount B two) ∈ theory M x) :
    ((b.orderedRows B).degree t ≐ succ (succ (inst2 (b.orderedRows B).degreeTail t (var 0)))) ∈ theory M x := by
  rw [degreeTail_at]
  exact ipra_fact [lo := (ordered_list ord B).degree_large h (ordered_inside ht)] =>
    FactorVector.two_eq lo

theorem ordered_fit (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : (b.orderedRows B).withPartners.Valid M x (b.orderedCount B (succ two)))
    (ht : lt t (b.orderedCount B two) ∈ theory M x) :
    le (succ (succ (inst2 (b.orderedRows B).degreeTail t (var 0)))) b.v ∈ theory M x :=
  ipra_fact [eq := ordered_degree ord h ht,fit := (ordered_fit_iff ord (ordered_inside ht)).mp ht] =>
    le_congr eq (.eqRefl _) fit

theorem ordered_small (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : (b.orderedRows B).withPartners.Valid M x (b.orderedCount B (succ two)))
    (ht : lt t (b.orderedCount B one) ∈ theory M x) :
    (Primes.prime (succ (succ (inst2 (b.orderedRows B).degreeTail t (var 0)))) ⋏
      le (succ (succ (inst2 (b.orderedRows B).degreeTail t (var 0)))) B) ∈ theory M x := by
  have hj := ipra_fact [ht,cut := ordered_cut b B] => lt_of_lt_of_le ht cut
  have hk := ordered_inside hj
  obtain ⟨_,same,fit⟩ := (ordered_first_iff ord hk).mp ht
  ipra_derive [same,fit,eq := ordered_degree ord h hj,hp := (ordered_list ord B).modulus t hk]
  exact .andI (prime_congr (same.eqSymm.eqTrans eq) hp) (le_congr eq (.eqRefl _) fit)

#print axioms ordered_degree
#print axioms ordered_fit
#print axioms ordered_small

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
