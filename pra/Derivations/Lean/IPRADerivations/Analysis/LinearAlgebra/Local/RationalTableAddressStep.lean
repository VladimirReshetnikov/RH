import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors

/-! # Class addresses of occupied products

The complementary kernel moves the input address to the class of
the product whenever the product equals an occupied row. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def address (b : ClassTable) (l : PTm 1) :=
  indexClass b.E b.e b.d b.D b.v l

def step (b : ClassTable) (t a : PTm 1) :=
  kernelAddress b.E b.e b.d b.D (b.right t) (b.modulus t) a

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J t l s : PTm 1}

theorem Valid.address_step (h : b.Valid M x J) (ht : lt t J ∈ theory M x)
    (hl : lt l b.count ∈ theory M x) (eq : (b.mul t s ≐ l) ∈ theory M x) :
    (b.address l ≐ b.step t (b.address s)) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  ipra_derive [o := h.ord,a := h.ideal,pair,cap := h.length,hl,eq]
  have inside := lt_congr eq.eqSymm (.eqRefl b.limit) (lt_of_lt_of_le hl cap)
  ipra_rcases product_image o a pair inside as ⟨_,_,_,_,label⟩
  unfold address step
  ipra_rw [eq.eqSymm] using [subst_indexClass]
  exact label

#print axioms Valid.address_step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
