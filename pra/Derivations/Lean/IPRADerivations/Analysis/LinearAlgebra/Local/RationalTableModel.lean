import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProductCut

/-! # Multiplication and cutoff in a generated model

Products within the reserved interval determine their inputs and
multiply the padded sizes by the kernel degree. Products outside
the interval give a lower bound for that scaled size. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t l s : PTm 1}

theorem Valid.cancel (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (inside : lt (b.mul t l) b.limit ∈ theory M x)
    (eq : (b.mul t l ≐ b.mul t s) ∈ theory M x) :
    (l ≐ s) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  exact ipra_fact [o := h.ord,a := h.ideal,pair,inside,eq] => product_cancel o a pair inside eq

theorem Valid.size (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (inside : lt (b.mul t l) b.limit ∈ theory M x) :
    (paddedSize b.E b.e b.d b.D b.v (b.mul t l) ≐
      b.degree t * paddedSize b.E b.e b.d b.D b.v l) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  ipra_derive [o := h.ord,a := h.ideal,pair,inside]
  exact (product_image o a pair inside).andE₂.andE₂.andE₂.andE₁

theorem Valid.cut (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (out : lt (b.mul t l) b.limit ∉ theory M x) :
    le b.v (b.degree t * paddedSize b.E b.e b.d b.D b.v l) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  have ge := (mem_or_iff.mp (of_derivation (M := M) (x := x) .nil
    (lt_or_le (b.mul t l) b.limit))).resolve_left out
  exact ipra_fact [o := h.ord,a := h.ideal,pair,c := h.capacity,ge] => product_cut o a pair c ge

#print axioms Valid.cancel
#print axioms Valid.size
#print axioms Valid.cut

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
