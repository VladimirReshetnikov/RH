import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassProductCongruence

/-! # Two independent congruences suffice for the joint image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1} {k u v w : PTm 1}
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff mem_iff_iff)

def TagCongruence (M : PRAModel) (x : M.V) (E e d D k : PTm 1) (F : PTm 2) : Prop :=
  ∀ {a u v}, (classBit E e d D a ≐ one) ∈ theory M x →
    (classBit E e d D u ≐ one) ∈ theory M x → (classBit E e d D v ≐ one) ∈ theory M x →
    (inst2 F u (var 0) ≐ inst2 F v (var 0)) ∈ theory M x →
    (inst2 F (classTimes E e d D k a u) (var 0) ≐
      inst2 F (classTimes E e d D k a v) (var 0)) ∈ theory M x

theorem equal_tags (ord : orderData b.E b.e b.d b.D ∈ theory M x) (hu : b.Live M x u) (hv : b.Live M x v) :
    (b.label u ≐ b.label v) ∈ theory M x ↔
      (inst2 b.F u (var 0) ≐ inst2 b.F v (var 0)) ∈ theory M x ∧
      (inst2 b.G u (var 0) ≐ inst2 b.G v (var 0)) ∈ theory M x :=
  (mem_iff_iff.mp (ipra_fact [ord,hu,hv] => label_iff ord hu hv)).trans mem_and_iff

theorem product_congruence (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (f : TagCongruence M x b.E b.e b.d b.D k b.F)
    (g : TagCongruence M x b.E b.e b.d b.D k b.G) :
    b.ProductCongruence M x k := by
  intro a u v ha hu hv eq
  obtain ⟨s,t⟩ := (equal_tags ord hu hv).mp eq
  exact (equal_tags ord (p.active ord ha hu) (p.active ord ha hv)).mpr
    ⟨f ha hu hv s,g ha hu hv t⟩

#print axioms equal_tags
#print axioms product_congruence

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
