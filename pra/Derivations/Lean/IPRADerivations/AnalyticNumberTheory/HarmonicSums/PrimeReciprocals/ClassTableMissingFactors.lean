import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeSquare
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCover

/-! # The unselected part of the sieve

Use the entire sieve cutoff as the bound for the initial
degree-one block. If we keep that block above the exceptional
primes, every other factor is small in reciprocal weight. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}
variable {V : PTm 2}

theorem ordered_missing (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : (b.orderedRows b.v).withPartners.Valid M x (b.orderedCount b.v (succ two)))
    (keep : ∀ t, lt t (b.orderedCount b.v one) ∈ theory M x →
      le (two + B) ((b.orderedRows b.v).modulus t) ∈ theory M x →
      WeightedSelection.selected M x V t (var 0))
    (ht : lt t (b.orderedCount b.v two) ∈ theory M x)
    (off : ¬ (lt t (b.orderedCount b.v one) ∈ theory M x ∧ WeightedSelection.selected M x V t (var 0))) :
    ReciprocalSquareProduct.admissible M x B (inst2 (b.orderedRows b.v).baseTail t (var 0))
      (inst2 (b.orderedRows b.v).degreeTail t (var 0)) := by
  have hk := ordered_inside ht
  refine (ordered_list ord b.v).degree_admissible h hk ?_
  intro high eq
  have fit := (ordered_fit_iff ord hk).mp ht
  have early := (ordered_first_iff ord hk).mpr ⟨fit,eq,fit⟩
  refine off ⟨early,keep t early ?_⟩
  rw [baseTail_at] at high
  ipra_derive [high,hp := (ordered_list ord b.v).modulus t hk]
  exact le_congr (.eqRefl _) (eq_add_of_le hp.andE₁).eqSymm (add_le_add_left two high)

#print axioms ordered_missing

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
