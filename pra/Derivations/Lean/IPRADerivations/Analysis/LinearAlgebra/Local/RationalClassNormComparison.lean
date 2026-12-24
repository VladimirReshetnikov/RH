import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductNorm

/-! # Comparing products of class cofactors using a common multiplier -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {E e d D k i j : PTm 1} {A Z u v : PTm 1}

theorem ElementNorm.mul (hu : ElementNorm M x E d u) (ord : orderData E e d D ∈ theory M x)
    (hv : ElementNorm M x E d v) : ElementNorm M x E d (u*v) := by
  obtain ⟨X,ix,f⟩ := hu
  obtain ⟨Y,iy,g⟩ := hv
  refine ⟨algMul E d X Y,ipra_fact [ord,ix,iy] => integer_product ord.andE₂.andE₁ ix iy,?_⟩
  ipra_derive [ord,ix,iy,f,g]
  exact (congrMul f g).eqTrans (norm_product ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ix iy)

theorem ClassPresentations.norm_factors (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) :
    ElementNorm M x E d ((classCofactor E e d D k i * classCofactor E e d D k j) *
      (classRelativeSize E e d D k i * classRelativeSize E e d D k j)) := by
  apply ((h.norm_pair ord hi).1.mul ord (h.norm_pair ord hj).1).congr
  ipra_derive []
  ipra_ring

#print axioms ElementNorm.mul
#print axioms ClassPresentations.norm_factors

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
