import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProductCut
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMultiplicationTable

/-! # Detecting multiples in the table of ideal classes

For an occupied row the image of multiplication by a factor is
exactly the set picked out by its kernel test. Separation of two
kernels therefore preserves the earlier image test. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff mem_iff_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division (multiple)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t i l s : PTm 1}

theorem Valid.multiple_iff (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (hl : lt l b.count ∈ theory M x) :
    multiple M x b.tableProducts b.limit t l ↔ b.test t l ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  constructor
  · rintro ⟨s,_,eq⟩
    rw [tableProducts_at] at eq
    ipra_derive [o := h.ord,a := h.ideal,pair,hl,len := h.length,eq]
    exact product_test o a pair (lt_of_lt_of_le hl len) eq
  · intro test
    have pre := ipra_fact [o := h.ord,a := h.ideal,pair,c := h.capacity,hl,test] =>
      product_preimage o a pair c hl test
    obtain ⟨hs,hit⟩ := mem_and_iff.mp pre
    refine ⟨_,hs,?_⟩
    rw [tableProducts_at]
    exact hit

theorem Valid.earlier (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (hi : lt i t ∈ theory M x) (inside : lt (b.mul t l) b.limit ∈ theory M x) :
    multiple M x b.tableProducts b.limit i (b.mul t l) ↔
      multiple M x b.tableProducts b.limit i l := by
  have hiN := ipra_fact [hi,ht] => Order.lt_trans hi ht
  obtain ⟨hl,hy⟩ := h.occupied ht inside
  rw [h.multiple_iff hiN hy,h.multiple_iff hiN hl]
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  obtain ⟨_,_,_,_,_,old⟩ := h.pair i hiN
  obtain ⟨_,_,_,_,sep⟩ := h.separate t i ht hi
  apply mem_iff_iff.mp
  ipra_derive [o := h.ord,a := h.ideal,pair,old,sep,inside]
  exact product_earlier o a pair old.andE₁ old.andE₂.andE₂.andE₂.andE₁ sep inside

#print axioms Valid.multiple_iff
#print axioms Valid.earlier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
