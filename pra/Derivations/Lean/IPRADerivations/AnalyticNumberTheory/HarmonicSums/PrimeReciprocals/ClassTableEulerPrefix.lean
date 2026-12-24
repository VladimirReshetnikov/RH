import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableEulerParameters

/-! # Which factors contribute to the dyadic Euler product?

For a listed kernel, equality of degree and modulus is the
residue-degree-one test. The sieve cutoff is large enough that
no additional size restriction occurs in this test. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
variable {M : PRAModel} {x : M.V} {E e d D A r L H : PTm 1}

theorem euler_first_iff (ord : orderData E e d D ∈ theory M x) (A r L H : PTm 1) :
    let b := eulerTable E e d D A r L H
    let B := pw two L
    ∀ t, lt t (b.orderedCount B (succ two)) ∈ theory M x →
      (lt t (b.orderedCount B one) ∈ theory M x ↔
       ((b.orderedRows B).degree t ≐ (b.orderedRows B).modulus t) ∈ theory M x ∧
       le ((b.orderedRows B).modulus t) B ∈ theory M x) := by
  intro b B t ht
  rw [ordered_first_iff (b := b) ord ht]
  constructor
  · rintro ⟨_,eq,lo⟩
    exact ⟨eq,ipra_fact [eq,lo] => le_congr eq (.eqRefl _) lo⟩
  · rintro ⟨eq,lo⟩
    have fit := ipra_fact [eq,lo] => le_congr eq.eqSymm (.eqRefl _) lo
    exact ⟨ipra_fact [fit,bound := euler_range ord A r L H] => le_trans fit bound,eq,fit⟩

#print axioms euler_first_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
