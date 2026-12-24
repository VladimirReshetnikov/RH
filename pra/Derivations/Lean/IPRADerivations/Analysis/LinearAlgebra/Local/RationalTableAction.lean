import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableLabels

/-! # Label actions on occupied products

An in-range product has an occupied input. Its class therefore
satisfies the action law on active class addresses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def Acts (b : ClassTable) (M : PRAModel) (x : M.V) (t r : PTm 1)
    (act : PTm 3) (p : PTm 2) (z : PTm 1) : Prop :=
  ∀ i j, (classBit b.E b.e b.d b.D i ≐ one) ∈ theory M x → lt j r ∈ theory M x →
    (inst3 act (kernelAddress b.E b.e b.d b.D (b.right t) (b.modulus t) i) j (var 0) ≐
      inst2 p (inst3 act i j (var 0)) z) ∈ theory M x

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t l r j z : PTm 1}
    {act : PTm 3} {p : PTm 2}

theorem Valid.active (_h : b.Valid M x N) (hl : lt l b.count ∈ theory M x) :
    (classBit b.E b.e b.d b.D (indexClass b.E b.e b.d b.D b.v l) ≐ one) ∈ theory M x := by
  ipra_derive [hl]
  exact ((classRow_iff _ _ _ _ _ _ _).iffMp (index_entry hl).andE₁).andE₁

theorem Valid.action (h : b.Valid M x N) (ht : lt t N ∈ theory M x)
    (move : b.Acts M x t r act p z) (hj : lt j r ∈ theory M x)
    (inside : lt (b.mul t l) b.limit ∈ theory M x) :
    (inst3 (tableLabels b.E b.e b.d b.D b.v act) (b.mul t l) j (var 0) ≐
      inst2 p (inst3 (tableLabels b.E b.e b.d b.D b.v act) l j (var 0)) z) ∈ theory M x := by
  have law := move _ j (h.active (h.occupied ht inside).1) hj
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  rw [tableLabels_at,tableLabels_at]
  ipra_derive [o := h.ord,a := h.ideal,pair,inside,law]
  exact product_label o a pair inside law

#print axioms Valid.active
#print axioms Valid.action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
