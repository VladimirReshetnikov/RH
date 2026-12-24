import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNormProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws

/-! # The action of a product on norm addresses -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open private address_congr from IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplicationLaws

theorem RelativeNorm.active (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (hi : (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x) :
    (classBit q.E q.e q.d q.D (normAddress p q ν n k i) ≐ one) ∈ theory M x :=
  ipra_fact [ord := h.target,a := (h.canonical c hi).1.full] => (class_list ord a).andE₂.andE₁

theorem RelativeNorm.principal (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) :
    (normAddress p q ν n k (classIndex p.E p.e p.d p.D (identityMat p.d)) ≐
      classIndex q.E q.e q.d q.D (identityMat q.d)) ∈ theory M x :=
  h.order.address h c
    (ipra_fact [ord := h.source,a := h.order.source] => (class_list ord a).andE₂.andE₁)
    (by ipra_derive []; exact .eqRefl _)

theorem RelativeNorm.action (h : RelativeNorm M x p q ν n)
    (c : ClassPresentations M x p.E p.e p.d p.D k) (hi : (classBit p.E p.e p.d p.D i ≐ one) ∈ theory M x)
    (hj : (classBit p.E p.e p.d p.D j ≐ one) ∈ theory M x) :
    (normAddress p q ν n k (classTimes p.E p.e p.d p.D k i j) ≐
      kernelAddress q.E q.e q.d q.D (inst2 ν (normBasis p k i) (var 0)) (pw k n)
        (normAddress p q ν n k j)) ∈ theory M x := by
  obtain ⟨g,e⟩ := h.canonical c hj
  have a := c.read hi
  have iy := a.integral.2
  have hk := a.positive
  have prod := g.kernel h a (c.modulus.contains hi)
  have eq := ipra_fact [ord := h.source,b := g.source,iy,hk,e] =>
    (kernel_on_class ord b iy hk).eqSymm.eqTrans
      (address_congr p.E p.e p.d p.D (normBasis p k i) k e)
  have tag := prod.address h c (c.active h.source hi hj) eq
  ipra_derive [tag,ord := h.target,b := g.full,it := h.integral iy,hk]
  exact tag.eqTrans (kernel_on_class ord b it (pw_one_le hk n)).eqSymm

#print axioms RelativeNorm.active
#print axioms RelativeNorm.principal
#print axioms RelativeNorm.action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
