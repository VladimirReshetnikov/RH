import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProductTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableSizes

/-! # Certificates for a finite list of multiplication kernels

Only the multiplier programs are needed to compute products. The
certificates can vary with the address and the point of the model.
Separation is required for distinct addresses, including those
having the same rational prime below them. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)

structure Valid (b : ClassTable) (M : PRAModel) (x : M.V) (N : PTm 1) : Prop where
  ord : orderData b.E b.e b.d b.D ∈ theory M x
  ideal : fullIdeal b.E b.A b.d ∈ theory M x
  capacity : le (tableFactor b.e b.d b.D) b.C ∈ theory M x
  pair : ∀ t, lt t N ∈ theory M x → ∃ R H I J L,
    kernelPair b.E b.e b.d (b.left t) (b.right t) R (b.modulus t) H I J L ∈ theory M x
  separate : ∀ t i, lt t N ∈ theory M x → lt i t ∈ theory M x → ∃ U V F W,
    separates b.E b.e b.d (b.left t) (b.modulus t) (b.left i) (b.modulus i) U V F W ∈ theory M x

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t i l s : PTm 1}

theorem Valid.length (h : b.Valid M x N) :
    le b.count b.limit ∈ theory M x :=
  ipra_fact [a := h.ord,c := h.capacity] => padded_length b.v a c

theorem Valid.occupied (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (inside : lt (b.mul t l) b.limit ∈ theory M x) :
    lt l b.count ∈ theory M x ∧ lt (b.mul t l) b.count ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  apply mem_and_iff.mp
  ipra_derive [o := h.ord,a := h.ideal,pair,inside]
  ipra_rcases product_image o a pair inside as ⟨hl,hy,_,_,_⟩
  exact .andI hl hy

#print axioms Valid.length
#print axioms Valid.occupied

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
