import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductTranslation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableTagAction

/-! # Product tags for a table of paired kernels

The complementary multiplier gives the class shift. For selected
factors only the label of the shifted principal class needs testing. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J N k : PTm 1} {F G W : PTm 2}

theorem Valid.product_tags (h : b.Valid M x J)
    (c : ClassPresentations M x b.E b.e b.d b.D k)
    (f : (b.tagImage F G).ProductCongruence M x k)
    (sel : ∀ t, lt t J ∈ theory M x → lt t N ∈ theory M x →
      WeightedSelection.selected M x W t (var 0) →
      ((b.tagImage F G).label (b.step t b.principal) ≐ zero) ∈ theory M x) :
    b.TagFactors M x W N J F G ((b.tagImage F G).productTag k F)
      ((b.tagImage F G).productTag k G) := by
  refine ⟨?_,sel⟩
  intro t ht
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  have rev := ipra_fact [o := h.ord,pair] => kernelPair_swap o.andE₁.andE₁ pair
  intro a u w ha hu hw hit
  exact f.translates h.ord c rev ha hu hw hit

theorem ordered_product_tags (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x)
    (c : ClassPresentations M x b.E b.e b.d b.D k)
    (f : (b.tagImage F G).ProductCongruence M x k)
    (sel : ∀ t, lt t (b.orderedCount B two) ∈ theory M x →
      lt t (b.orderedCount B one) ∈ theory M x → WeightedSelection.selected M x W t (var 0) →
      ((b.tagImage F G).label ((b.orderedRows B).withPartners.step t b.principal) ≐ zero)
        ∈ theory M x) :
    (b.orderedRows B).withPartners.TagFactors M x W
      (b.orderedCount B one) (b.orderedCount B two) F G
      ((b.tagImage F G).productTag k F) ((b.tagImage F G).productTag k G) := by
  have valid := (ordered_valid ord a cap h B).prefix (ordered_length b B)
  exact valid.product_tags (F := F) (G := G) c f sel

#print axioms Valid.product_tags
#print axioms ordered_product_tags

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
