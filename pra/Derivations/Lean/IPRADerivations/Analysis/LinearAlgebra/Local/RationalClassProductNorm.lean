import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRelativeSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeSizeTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeSizeProduct

/-! # Principal norms comparing products, indices and their class representatives -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralAdjugate (weight)

variable {M : PRAModel} {x : M.V} {E e d D k i j : PTm 1} {A Z u v : PTm 1}

theorem ElementNorm.congr (f : ElementNorm M x E d u) (eq : (u ≐ v) ∈ theory M x) :
    ElementNorm M x E d v := by
  obtain ⟨X,ix,h⟩ := f
  exact ⟨X,ix,ipra_fact [eq,h] => eq.eqSymm.eqTrans h⟩

theorem ClassPresentations.norm_member (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x) (z : InIdeal M x A d Z) :
    ElementNorm M x E d (classCofactor E e d D k (classIndex E e d D A) * relativeSize E A d Z) := by
  have idx := ipra_fact [ord,a] => class_list ord a
  obtain ⟨on,hit⟩ := mem_and_iff.mp (mem_and_iff.mp idx).2
  have b := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have tr := ipra_fact [ord,a,b,hit,iz := z.integral,mz := z.member] =>
    transfer_size ord a b hit iz mz
  obtain ⟨iy,t⟩ := mem_and_iff.mp tr
  obtain ⟨my,eq⟩ := mem_and_iff.mp t
  have p := h.read on
  obtain ⟨U,l⟩ := p.test iy my
  obtain ⟨_,_,r⟩ := p.residue
  refine ⟨U,ipra_fact [l] => l.andE₂.andE₁,?_⟩
  ipra_derive [ord,b,hk := p.positive,q := p.index ord b (h.modulus.contains on),r,my,l,eq]
  exact (congrMul (.eqRefl _) eq.eqSymm).eqTrans (cofactor_size ord b hk q r my l)

theorem ClassPresentations.norm_product_size (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) :
    ElementNorm M x E d (classCofactor E e d D k (classTimes E e d D k i j) *
      (classRelativeSize E e d D k i * classRelativeSize E e d D k j)) := by
  have a := ipra_fact [ord,hi] => (class_entry ord hi).andE₂.andE₁
  have b := ipra_fact [ord,hj] => (class_entry ord hj).andE₂.andE₁
  have p := h.read hi
  have q := h.read hj
  have c := h.product ord hi hj
  have z := c.mul ⟨p.integral.1,p.member⟩ ⟨q.integral.1,q.member⟩
  have wt := p.weight_product ord a b (h.modulus.contains hi)
  have eq := ipra_fact [ord,a,b,f := c.full,wt,ix := p.integral.1,mx := p.member,
    iy := q.integral.1,my := q.member,mxy := z.member] => product_size ord a b f wt ix mx iy my mxy
  exact (h.norm_member ord c.full z).congr (ipra_fact [eq] => congrMul (.eqRefl _) eq)

theorem ClassPresentations.norm_index (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x) :
    ElementNorm M x E d (weight A d * classRelativeSize E e d D k (classIndex E e d D A)) := by
  have idx := ipra_fact [ord,a] => class_list ord a
  obtain ⟨on,hit⟩ := mem_and_iff.mp (mem_and_iff.mp idx).2
  have b := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have p := h.read on
  have tr := ipra_fact [ord,a,b,hit,iy := p.integral.1,my := p.member] =>
    send_size ord a b hit iy my
  obtain ⟨iz,t⟩ := mem_and_iff.mp tr
  obtain ⟨mz,eq⟩ := mem_and_iff.mp t
  exact ⟨_,iz,ipra_fact [ord,a,iz,mz,eq] =>
    (congrMul (.eqRefl _) eq).eqTrans (ideal_relative_exact ord a iz mz)⟩

#print axioms ElementNorm.congr
#print axioms ClassPresentations.norm_member
#print axioms ClassPresentations.norm_product_size
#print axioms ClassPresentations.norm_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
