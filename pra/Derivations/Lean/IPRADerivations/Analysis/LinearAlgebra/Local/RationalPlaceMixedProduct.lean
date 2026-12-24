import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceProducts

/-! # Controlling a pair of units with disjoint peaks -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q : PTm 1} {f : PlaceSizes}
variable {i j k l v w : PTm 1}
variable {A B F L : PTm 1}

/-- At any place at least one factor is small. Apply this at a place
detecting the height of the product. -/
theorem PlaceComparison.mixed_product (h : PlaceComparison M x p n q f)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (av : le (unitSize p.d p.D v) A ∈ theory M x)
    (aw : le (unitSize p.d p.D w) A ∈ theory M x)
    (fv : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x → le (f.atCell k l v) F ∈ theory M x)
    (fw : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x → le (f.atCell k l w) F ∈ theory M x)
    (distinct : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
      le (f.atCell k l v) L ∈ theory M x ∨ le (f.atCell k l w) L ∈ theory M x)
    (margin : le (two * F * L + f.η * A * A) (f.Q * f.R * B) ∈ theory M x) :
    le (unitSize p.d p.D (algMul p.E p.d v w)) B ∈ theory M x := by
  obtain ⟨k,l,hk,hl,ineq⟩ := h.product_height ord a b
  have prod : le (two * f.atCell k l v * f.atCell k l w) (two * F * L) ∈ theory M x := by
    rcases distinct k l hk hl with off | off
    · ipra_derive [off,hi := fw k l hk hl]
      have e := Common.mul_le_mul (mul_le_mul_left two off) hi
      exact le_congr (.eqRefl _) (by ipra_ring) e
    · exact ipra_fact [off,hi := fv k l hk hl] => Common.mul_le_mul (mul_le_mul_left two hi) off
  ipra_derive [hq := h.scale,hr := h.lower,ineq,prod,av,aw,margin]
  exact Common.mul_cancel_le (Common.one_le_mul _ _ hq hr) (le_trans ineq
    (le_trans (Common.add_le_add prod (Common.mul_le_mul (mul_le_mul_left _ av) aw)) margin))

#print axioms PlaceComparison.mixed_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
